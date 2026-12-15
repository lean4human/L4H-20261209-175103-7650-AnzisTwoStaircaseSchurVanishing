import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Group.Pi.Basic

namespace AnzisTwoStaircaseSchurVanishing

open scoped Classical in
/-- Count any additional unobserved coordinates as a factor in the sample space. -/
theorem card_unused_sample {A B : Type*} [Fintype A] [Fintype B]
    (event : A → Prop) :
    Fintype.card {p : A × B // event p.1} =
      Fintype.card {a : A // event a} * Fintype.card B := by
  let e : {p : A × B // event p.1} ≃ {a : A // event a} × B :=
    { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
      invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]

end AnzisTwoStaircaseSchurVanishing
