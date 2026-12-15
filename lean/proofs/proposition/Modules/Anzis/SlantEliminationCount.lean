import Anzis.SlantRecurrence
import Mathlib.Data.Fintype.BigOperators

namespace AnzisTwoStaircaseSchurVanishing

def topAfterElimination {F ι : Type*} [Field F] [DecidableEq ι] (t : ι → F)
    (target : ι) : ι → F :=
  fun b => if b = target then 0 else t b

/-- Keeping the top row fixed, aligned column subtraction preserves all free choices. -/
def eliminateSample {F ι : Type*} [Field F] [DecidableEq ι] {n : ℕ}
    (t : ι → F) (pivot target : ι) (hne : pivot ≠ target) (hnonzero : t pivot ≠ 0) :
    {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = t b} ≃
      {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = topAfterElimination t target b} where
  toFun a := ⟨fun b d =>
    if b = target then a.val b d - t target / t pivot * a.val pivot d else a.val b d, by
      intro b
      by_cases h : b = target
      · subst b
        simp [topAfterElimination, a.property, div_mul_cancel₀ _ hnonzero]
      · simp [topAfterElimination, h, a.property]⟩
  invFun a := ⟨fun b d =>
    if b = target then a.val b d + t target / t pivot * a.val pivot d else a.val b d, by
      intro b
      by_cases h : b = target
      · subst b
        simp [topAfterElimination, a.property, hne, div_mul_cancel₀ _ hnonzero]
      · simp [topAfterElimination, h, a.property]⟩
  left_inv a := by
    apply Subtype.ext
    funext b d
    by_cases h : b = target
    · simp [h, hne]
    · simp [h]
  right_inv a := by
    apply Subtype.ext
    funext b d
    by_cases h : b = target
    · simp [h, hne]
    · simp [h]

theorem finiteProfile_eliminateSample {F ι : Type*} [Field F] [DecidableEq ι] {n : ℕ}
    (t : ι → F) (pivot target : ι) (hne : pivot ≠ target) (hnonzero : t pivot ≠ 0)
    (a : {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = t b}) :
    finiteProfile (eliminateSample t pivot target hne hnonzero a).val =
      subtractBlock (finiteProfile a.val) pivot target (t target / t pivot) := by
  funext b d
  by_cases hb : b = target <;> by_cases hd : 0 ≤ d ∧ d.toNat < n + 1 <;>
    simp only [finiteProfile, subtractBlock, eliminateSample, hb, hd, ite_true, ite_false,
      true_and, dite_true, dite_false, Equiv.coe_fn_mk, mul_zero, sub_zero]

open scoped Classical in
theorem count_fixed_top_eliminate {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {n : ℕ}
    (label : Fin (n + 1) → ι × ℕ) (t : ι → F)
    (pivot target : ι) (hne : pivot ≠ target) (hnonzero : t pivot ≠ 0)
    (source : Fin (n + 1) → Fin (n + 1))
    (hsource : ∀ j, (label j).1 = target → label (source j) = (pivot, (label j).2)) :
    Fintype.card
        {a : {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = t b} //
          (slantMatrix label (finiteProfile a.val)).det = 0} =
      Fintype.card
        {a : {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = topAfterElimination t target b} //
          (slantMatrix label (finiteProfile a.val)).det = 0} := by
  apply Fintype.card_congr
  apply (eliminateSample t pivot target hne hnonzero).subtypeEquiv
  intro a
  rw [finiteProfile_eliminateSample,
    det_subtractBlock label (finiteProfile a.val) pivot target hne _ source hsource]

end AnzisTwoStaircaseSchurVanishing
