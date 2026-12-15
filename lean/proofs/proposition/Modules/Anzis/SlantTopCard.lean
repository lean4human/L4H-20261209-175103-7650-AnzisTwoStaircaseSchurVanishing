import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace AnzisTwoStaircaseSchurVanishing

open scoped Classical in
/-- Prescribed entries of a finite vector contribute no choices. -/
theorem card_prescribed_entries {F ι : Type*} [Fintype F] [Fintype ι]
    (s : Finset ι) (v : ι → F) :
    Fintype.card {t : ι → F // ∀ b ∈ s, t b = v b} =
      Fintype.card F ^ (Fintype.card ι - s.card) := by
  classical
  let e : {t : ι → F // ∀ b ∈ s, t b = v b} ≃ ({b : ι // b ∉ s} → F) :=
    { toFun := fun t b => t.val b
      invFun := fun f => ⟨fun b => if h : b ∈ s then v b else f ⟨b, h⟩,
        fun b hb => by simp [hb]⟩
      left_inv := by
        intro t
        apply Subtype.ext
        funext b
        by_cases hb : b ∈ s
        · simp [hb, t.property b hb]
        · simp [hb]
      right_inv := by
        intro f
        funext b
        simp [b.property] }
  rw [Fintype.card_congr e, Fintype.card_fun]
  simp

end AnzisTwoStaircaseSchurVanishing
