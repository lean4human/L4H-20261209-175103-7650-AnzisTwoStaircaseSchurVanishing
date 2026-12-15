import Anzis.SlantCounting
import Anzis.SlantRecurrence
import Mathlib.Data.Fin.Tuple.Basic

namespace AnzisTwoStaircaseSchurVanishing

/-- Deleting the pivot row and column frees the leading choices in the other blocks.
    One independent trailing choice from the pivot block is discarded. -/
def pivotSampleEquiv {F ι : Type*} [DecidableEq ι] {n : ℕ} (pivot : ι) (t : ι → F) :
    {a : ι → Fin (n + 2) → F // ∀ b, a b 0 = t b} ≃
      {b : ι → Fin (n + 1) → F // b pivot 0 = t pivot} × F where
  toFun a := (⟨minorSample a.val pivot, by simpa [minorSample] using a.property pivot⟩,
    a.val pivot (Fin.last (n + 1)))
  invFun p := ⟨fun b =>
    if b = pivot then Fin.snoc (p.1.val b) p.2 else Fin.cons (t b) (p.1.val b), by
      intro b
      by_cases h : b = pivot
      · subst b
        simpa using p.1.property
      · simp [h]⟩
  left_inv a := by
    apply Subtype.ext
    funext b i
    by_cases h : b = pivot
    · subst b
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [minorSample]
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [h, a.property]
      · simp [minorSample, h]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext b i
      by_cases h : b = pivot
      · subst b
        simp [minorSample]
      · simp [minorSample, h]
    · simp

open scoped Classical in
theorem count_fixed_top_minor {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {n : ℕ}
    (label : Fin (n + 2) → ι × ℕ) (j : Fin (n + 2)) (pivot : ι)
    (hj : label j = (pivot, 0)) (hpivot : ∀ k, label k = (pivot, 0) → k = j)
    (t : ι → F) (ht : ∀ c, c ≠ pivot → t c = 0) (hne : t pivot ≠ 0) :
    Fintype.card
        {a : {a : ι → Fin (n + 2) → F // ∀ b, a b 0 = t b} //
          (slantMatrix label (finiteProfile a.val)).det = 0} =
      Fintype.card
        {a : {a : ι → Fin (n + 1) → F // a pivot 0 = t pivot} //
          (slantMatrix (minorLabel label j pivot) (finiteProfile a.val)).det = 0} *
        Fintype.card F := by
  let e := pivotSampleEquiv (n := n) pivot t
  let event (a : {a : ι → Fin (n + 1) → F // a pivot 0 = t pivot}) :=
    (slantMatrix (minorLabel label j pivot) (finiteProfile a.val)).det = 0
  rw [← card_unused_sample (B := F) event]
  apply Fintype.card_congr
  apply e.subtypeEquiv
  intro a
  exact det_zero_iff_sample_minor label a.val j pivot hj hpivot
    (fun b hb => (a.property b).trans (ht b hb)) ((a.property pivot).symm ▸ hne)

end AnzisTwoStaircaseSchurVanishing
