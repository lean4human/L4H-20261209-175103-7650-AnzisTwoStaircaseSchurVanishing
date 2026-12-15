import Anzis.SlantBlocks

namespace AnzisTwoStaircaseSchurVanishing

/-- Store one value per possible diagonal, padding out the coefficients of shorter blocks. -/
def finiteProfile {F ι : Type*} [Zero F] {n : ℕ} (a : ι → Fin n → F) :
    ι → ℤ → F :=
  fun b d => if h : 0 ≤ d ∧ d.toNat < n then a b ⟨d.toNat, h.2⟩ else 0

theorem finiteProfile_negative {F ι : Type*} [Zero F] {n : ℕ}
    (a : ι → Fin n → F) (b : ι) (d : ℤ) (hd : d < 0) :
    finiteProfile a b d = 0 := by
  simp [finiteProfile, not_le_of_gt hd]

theorem finiteProfile_top {F ι : Type*} [Zero F] {n : ℕ}
    (a : ι → Fin (n + 1) → F) (b : ι) :
    finiteProfile a b 0 = a b 0 := by
  simp [finiteProfile]

def minorSample {F ι : Type*} [DecidableEq ι] {n : ℕ}
    (a : ι → Fin (n + 1) → F) (pivot : ι) : ι → Fin n → F :=
  fun b d => a b (if b = pivot then d.castSucc else d.succ)

theorem minorProfile_eq_finiteProfile {F ι : Type*} [Zero F] [DecidableEq ι] {n : ℕ}
    (a : ι → Fin (n + 1) → F) (pivot b : ι) (d : ℤ)
    (hd : d < n) (hzeros : ∀ c, c ≠ pivot → a c 0 = 0) :
    minorProfile (finiteProfile a) pivot b d =
      finiteProfile (minorSample a pivot) b d := by
  by_cases hb : b = pivot
  · by_cases hn : 0 ≤ d
    · have hsmall : d.toNat < n := by omega
      have hlarge : d.toNat < n + 1 := by omega
      simp [minorProfile, finiteProfile, minorSample, hb, hn, hsmall, hlarge,
        Fin.castSucc]
    · simp [minorProfile, finiteProfile, hb, hn]
  · have hm : d + 1 < (n + 1 : ℕ) := by omega
    by_cases hn : 0 ≤ d
    · have hpos : 0 ≤ d + 1 := by omega
      have hs : d.toNat < n := by omega
      have hnat : (d + 1).toNat = d.toNat + 1 := by omega
      simp [minorProfile, finiteProfile, minorSample, hb, hn, hs, hpos,
        hnat, Fin.succ]
    · by_cases hz : d = -1
      · subst d
        simp [minorProfile, finiteProfile, hb, hzeros b hb]
      · have hneg : ¬ 0 ≤ d + 1 := by omega
        simp [minorProfile, finiteProfile, hb, hn, hneg]

theorem det_zero_iff_sample_minor {F ι : Type*} [Field F] [DecidableEq ι] {n : ℕ}
    (label : Fin (n + 1) → ι × ℕ) (a : ι → Fin (n + 1) → F)
    (j : Fin (n + 1)) (pivot : ι) (hj : label j = (pivot, 0))
    (hpivot : ∀ k, label k = (pivot, 0) → k = j)
    (hzeros : ∀ c, c ≠ pivot → a c 0 = 0)
    (hne : a pivot 0 ≠ 0) :
    (slantMatrix label (finiteProfile a)).det = 0 ↔
      (slantMatrix (minorLabel label j pivot) (finiteProfile (minorSample a pivot))).det = 0 := by
  rw [det_zero_iff_pivot_minor label (finiteProfile a) j pivot hj hpivot
    (finiteProfile_negative a) (by simpa only [finiteProfile_top] using hzeros)
    (by simpa only [finiteProfile_top] using hne)]
  have he :
      slantMatrix (minorLabel label j pivot) (minorProfile (finiteProfile a) pivot) =
        slantMatrix (minorLabel label j pivot) (finiteProfile (minorSample a pivot)) := by
    ext r c
    apply minorProfile_eq_finiteProfile
    · have hr := r.isLt
      omega
    · exact hzeros
  rw [he]

end AnzisTwoStaircaseSchurVanishing
