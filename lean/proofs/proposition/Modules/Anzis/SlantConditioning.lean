import Anzis.SlantCounting
import Anzis.SlantRecurrence
import Mathlib.Data.Fin.Tuple.Basic

namespace AnzisTwoStaircaseSchurVanishing

/-- Fixing a row of leading coefficients leaves all trailing choices free. -/
def fixedTopEquiv {F ι : Type*} {n : ℕ} (t : ι → F) :
    {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = t b} ≃ (ι → Fin n → F) where
  toFun a b i := a.val b i.succ
  invFun a := ⟨fun b => Fin.cons (t b) (a b), fun _ => Fin.cons_zero _ _⟩
  left_inv a := by
    apply Subtype.ext
    funext b i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [a.property]
    · simp
  right_inv a := by
    funext b i
    simp

open scoped Classical in
theorem card_fixed_top {F ι : Type*} [Fintype F] [Fintype ι] {n : ℕ}
    (t : ι → F) :
    Fintype.card {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = t b} =
      Fintype.card F ^ (n * Fintype.card ι) := by
  rw [Fintype.card_congr (fixedTopEquiv t)]
  simp [pow_mul]

open scoped Classical in
/-- A cardinality with conditions on the leading coefficients is the sum over
    all admissible leading coefficient tuples. -/
theorem card_condition_top {F ι : Type*} [Fintype F] [Fintype ι] {n : ℕ}
    (admissible : (ι → F) → Prop) (event : (ι → Fin (n + 1) → F) → Prop) :
    Fintype.card {a : ι → Fin (n + 1) → F // admissible (fun b => a b 0) ∧ event a} =
      ∑ t : {t : ι → F // admissible t},
        Fintype.card {a : {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = t.val b} //
          event a.val} := by
  let e :
      {a : ι → Fin (n + 1) → F // admissible (fun b => a b 0) ∧ event a} ≃
        Σ t : {t : ι → F // admissible t},
          {a : {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = t.val b} // event a.val} :=
    { toFun := fun a => ⟨⟨fun b => a.val b 0, a.property.1⟩,
        ⟨⟨a.val, fun _ => rfl⟩, a.property.2⟩⟩
      invFun := fun p => ⟨p.2.val.val, by
        have htop : (fun b => p.2.val.val b 0) = p.1.val := funext p.2.val.property
        exact ⟨htop.symm ▸ p.1.property, p.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨t, ht⟩, ⟨⟨a, ha⟩, he⟩⟩
        dsimp
        have heq : (fun b => a b 0) = t := funext ha
        subst t
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

end AnzisTwoStaircaseSchurVanishing
