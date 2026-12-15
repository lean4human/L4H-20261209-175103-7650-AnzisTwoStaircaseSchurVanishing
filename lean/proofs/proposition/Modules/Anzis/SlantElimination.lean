import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace AnzisTwoStaircaseSchurVanishing

/-- Replace each selected column by itself plus a prescribed multiple of its
    source column. A source column may be used more than once. -/
def updateColumns {F ι : Type*} [Field F] [DecidableEq ι]
    (A : Matrix ι ι F) (cols : Finset ι) (source : ι → ι) (scale : ι → F) :
    Matrix ι ι F :=
  fun r j => if j ∈ cols then A r j + scale j * A r (source j) else A r j

theorem det_updateColumns {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι F) (cols : Finset ι) (source : ι → ι) (scale : ι → F)
    (hsource : ∀ j ∈ cols, source j ∉ cols) :
    (updateColumns A cols source scale).det = A.det := by
  induction cols using Finset.induction_on with
  | empty =>
    have hempty : updateColumns A ∅ source scale = A := by
      ext r j
      simp [updateColumns]
    rw [hempty]
  | @insert j cols hj ih =>
    let M := updateColumns A cols source scale
    have hs0 : source j ∉ insert j cols := hsource j (Finset.mem_insert_self j cols)
    have hs : source j ∉ cols := fun h => hs0 (Finset.mem_insert_of_mem h)
    have hne : j ≠ source j := by
      intro he
      exact hs0 (he ▸ Finset.mem_insert_self j cols)
    have hm : updateColumns A (insert j cols) source scale =
        M.updateCol j (fun r => M r j + scale j • M r (source j)) := by
      ext r k
      by_cases hk : k = j
      · subst k
        simp [updateColumns, M, hj, hs, smul_eq_mul]
      · simp [updateColumns, M, hk, Matrix.updateCol_ne]
    rw [hm, Matrix.det_updateCol_add_smul_self M hne, ih]
    exact fun k hk hk' => hsource k (Finset.mem_insert_of_mem hk) (Finset.mem_insert_of_mem hk')

theorem det_eq_zero_iff_minor {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (j : Fin (n + 1))
    (hj : A 0 j ≠ 0) (hzero : ∀ k, k ≠ j → A 0 k = 0) :
    A.det = 0 ↔ (A.submatrix Fin.succ j.succAbove).det = 0 := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single j]
  · have hv : (-1 : F) ^ j.val * A 0 j ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hj
    exact mul_eq_zero.trans (or_iff_right hv)
  · intro k _ hk
    simp [hzero k hk]
  · simp

end AnzisTwoStaircaseSchurVanishing
