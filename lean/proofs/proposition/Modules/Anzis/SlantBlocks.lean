import Anzis.SlantElimination

namespace AnzisTwoStaircaseSchurVanishing

/-- A column label gives the block and the column's position within that block. -/
def slantMatrix {F ι : Type*} {m : ℕ} (label : Fin m → ι × ℕ)
    (profile : ι → ℤ → F) : Matrix (Fin m) (Fin m) F :=
  fun r c => profile (label c).1 ((r.val : ℤ) - ((label c).2 : ℤ))

/-- Subtracting aligned columns translates only the profile of the selected block. -/
def subtractBlock {F ι : Type*} [Field F] [DecidableEq ι] (profile : ι → ℤ → F)
    (pivot target : ι) (factor : F) : ι → ℤ → F :=
  fun b d => if b = target then profile b d - factor * profile pivot d else profile b d

theorem det_subtractBlock {F ι : Type*} [Field F] [DecidableEq ι] {m : ℕ}
    (label : Fin m → ι × ℕ) (profile : ι → ℤ → F)
    (pivot target : ι) (hne : pivot ≠ target) (factor : F)
    (source : Fin m → Fin m)
    (hsource : ∀ j, (label j).1 = target → label (source j) = (pivot, (label j).2)) :
    (slantMatrix label (subtractBlock profile pivot target factor)).det =
      (slantMatrix label profile).det := by
  let cols := Finset.univ.filter fun j => (label j).1 = target
  have heq : slantMatrix label (subtractBlock profile pivot target factor) =
      updateColumns (slantMatrix label profile) cols source (fun _ => -factor) := by
    ext r j
    by_cases h : (label j).1 = target
    · simp [slantMatrix, subtractBlock, updateColumns, cols, h, hsource j h,
        sub_eq_add_neg]
    · simp [slantMatrix, subtractBlock, updateColumns, cols, h]
  rw [heq]
  apply det_updateColumns
  intro j hj
  have h : (label j).1 = target := by simpa [cols] using hj
  simp [cols, hsource j h, hne]

theorem first_row_support {F ι : Type*} [Zero F] {m : ℕ}
    (label : Fin (m + 1) → ι × ℕ) (profile : ι → ℤ → F)
    (hprofile : ∀ b d, d < 0 → profile b d = 0)
    (j : Fin (m + 1)) (hj : (label j).2 ≠ 0) :
    slantMatrix label profile 0 j = 0 := by
  apply hprofile
  change 0 - ((label j).2 : ℤ) < 0
  omega


/-- The remaining columns of the pivot block shift one position to the left. -/
def minorLabel {ι : Type*} [DecidableEq ι] {m : ℕ} (label : Fin (m + 1) → ι × ℕ)
    (j : Fin (m + 1)) (pivot : ι) (c : Fin m) : ι × ℕ :=
  let v := label (j.succAbove c)
  (v.1, if v.1 = pivot then v.2 - 1 else v.2)

/-- Deleting the first row advances the diagonals of each nonpivot block. -/
def minorProfile {F ι : Type*} [DecidableEq ι] (profile : ι → ℤ → F) (pivot : ι) :
    ι → ℤ → F :=
  fun b d => profile b (if b = pivot then d else d + 1)

theorem pivot_minor {F ι : Type*} [Field F] [DecidableEq ι] {m : ℕ}
    (label : Fin (m + 1) → ι × ℕ) (profile : ι → ℤ → F)
    (j : Fin (m + 1)) (pivot : ι)
    (hpivot : ∀ k, label k = (pivot, 0) → k = j) :
    (slantMatrix label profile).submatrix Fin.succ j.succAbove =
      slantMatrix (minorLabel label j pivot) (minorProfile profile pivot) := by
  ext r c
  by_cases hc : (label (j.succAbove c)).1 = pivot
  · have hcol : (label (j.succAbove c)).2 ≠ 0 := by
      intro hz
      exact Fin.succAbove_ne j c (hpivot _ (Prod.ext hc hz))
    simp only [slantMatrix, Matrix.submatrix_apply, minorLabel, minorProfile,
      Fin.val_succ, hc, ite_true]
    congr 1
    omega
  · simp only [slantMatrix, Matrix.submatrix_apply, minorLabel, minorProfile,
      Fin.val_succ, hc, ite_false]
    congr 1
    omega

theorem det_zero_iff_pivot_minor {F ι : Type*} [Field F] [DecidableEq ι] {m : ℕ}
    (label : Fin (m + 1) → ι × ℕ) (profile : ι → ℤ → F)
    (j : Fin (m + 1)) (pivot : ι) (hj : label j = (pivot, 0))
    (hpivot : ∀ k, label k = (pivot, 0) → k = j)
    (hprofile : ∀ b d, d < 0 → profile b d = 0)
    (hfirst : ∀ b, b ≠ pivot → profile b 0 = 0)
    (hnonzero : profile pivot 0 ≠ 0) :
    (slantMatrix label profile).det = 0 ↔
      (slantMatrix (minorLabel label j pivot) (minorProfile profile pivot)).det = 0 := by
  rw [← pivot_minor label profile j pivot hpivot]
  apply det_eq_zero_iff_minor _ j
  · simpa [slantMatrix, hj] using hnonzero
  · intro k hk
    by_cases hcol : (label k).2 = 0
    · have hb : (label k).1 ≠ pivot := fun h => hk (hpivot _ (Prod.ext h hcol))
      simpa [slantMatrix, hcol] using hfirst _ hb
    · exact first_row_support label profile hprofile k hcol

end AnzisTwoStaircaseSchurVanishing
