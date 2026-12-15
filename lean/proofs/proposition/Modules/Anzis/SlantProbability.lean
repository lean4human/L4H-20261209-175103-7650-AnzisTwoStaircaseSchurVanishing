import Anzis.SlantFixedTop
import Anzis.SlantTopCard
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace AnzisTwoStaircaseSchurVanishing

open scoped Classical in
noncomputable def activeBlocks {ι : Type*} [Fintype ι] (w : ι → ℕ) : Finset ι :=
  Finset.univ.filter fun b => 0 < w b

@[simp]
theorem mem_activeBlocks {ι : Type*} [Fintype ι] (w : ι → ℕ) (b : ι) :
    b ∈ activeBlocks w ↔ 0 < w b := by
  classical
  simp [activeBlocks]

noncomputable def nonsingularFactor (q : ℚ) (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range (k - 1), (1 - 1 / q ^ (i + 1))

theorem nonsingularFactor_succ (q : ℚ) {k : ℕ} (hk : 0 < k) :
    nonsingularFactor q (k + 1) = nonsingularFactor q k * (1 - 1 / q ^ k) := by
  unfold nonsingularFactor
  rw [show k + 1 - 1 = k by omega]
  have hz : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hz]
  rw [Finset.prod_range_succ, ← hz]

open scoped Classical in
theorem sum_ite_card {ι : Type*} [Fintype ι] (p : ι → Prop) (u v : ℚ) :
    (∑ i : ι, if p i then u else v) =
      (Fintype.card ι : ℚ) * v + (Fintype.card {i : ι // p i} : ℚ) * (u - v) := by
  have heq (i : ι) : (if p i then u else v) = v + (if p i then u - v else 0) := by
    by_cases h : p i <;> simp [h]
  simp only [heq, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  simp [nsmul_eq_mul, Fintype.card_subtype, mul_sub]

open scoped Classical in
theorem card_top_value {F ι : Type*} [Fintype F] [Fintype ι] (p : ι) (v : F) :
    Fintype.card {t : ι → F // t p = v} = Fintype.card F ^ (Fintype.card ι - 1) := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (q :=
    fun t : ι → F => ∀ b ∈ ({p} : Finset ι), t b = v) (fun t => by simp))]
  simpa using card_prescribed_entries ({p} : Finset ι) (fun _ => v)

open scoped Classical in
theorem card_top_value_and_zero {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (s : Finset ι) (p : ι) (v : F) (hv : v ≠ 0) :
    Fintype.card {t : {t : ι → F // t p = v} // ∀ b ∈ s, t.val b = 0} =
      if p ∈ s then 0 else Fintype.card F ^ (Fintype.card ι - (s.card + 1)) := by
  classical
  by_cases hp : p ∈ s
  · have he : IsEmpty {t : {t : ι → F // t p = v} // ∀ b ∈ s, t.val b = 0} :=
      ⟨fun t => hv (t.val.property.symm.trans (t.property p hp))⟩
    simp [hp]
  · let e :
      {t : {t : ι → F // t p = v} // ∀ b ∈ s, t.val b = 0} ≃
        {t : ι → F // ∀ b ∈ insert p s, t b = if b = p then v else 0} :=
      { toFun := fun t => ⟨t.val.val, fun b hb => by
          by_cases h : b = p
          · subst b
            simpa using t.val.property
          · simp [h, t.property b ((Finset.mem_insert.mp hb).resolve_left h)]⟩
        invFun := fun t =>
          ⟨⟨t.val, by simpa using t.property p (Finset.mem_insert_self p s)⟩,
            fun b hb => by
              have h : b ≠ p := fun he => hp (he ▸ hb)
              simpa [h] using t.property b (Finset.mem_insert_of_mem hb)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, card_prescribed_entries, Finset.card_insert_of_notMem hp, ite_eq_right hp]


open scoped Classical in
noncomputable def countWithTopValue {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {n : ℕ}
    (label : Fin (n + 1) → ι × ℕ) (p : ι) (v : F) : ℕ :=
  Fintype.card
    {a : {a : ι → Fin (n + 1) → F // a p 0 = v} //
      (slantMatrix label (finiteProfile a.val)).det = 0}

open scoped Classical in
theorem count_with_top_value_of_fixed {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {n : ℕ}
    (label : Fin (n + 1) → ι × ℕ) (w : ι → ℕ) (p : ι) (v : F) (hv : v ≠ 0)
    (hf : ∀ t : ι → F, (countFixedTop label t : ℚ) =
      (Fintype.card F : ℚ) ^ (n * Fintype.card ι) *
        (if ∀ b ∈ activeBlocks w, t b = 0 then 1
         else 1 - nonsingularFactor (Fintype.card F) (activeBlocks w).card)) :
    (countWithTopValue label p v : ℚ) =
      (Fintype.card F : ℚ) ^ (n * Fintype.card ι) *
        ((Fintype.card F : ℚ) ^ (Fintype.card ι - 1) *
          (1 - nonsingularFactor (Fintype.card F) (activeBlocks w).card) +
          (if p ∈ activeBlocks w then 0
           else (Fintype.card F : ℚ) ^ (Fintype.card ι - ((activeBlocks w).card + 1))) *
            nonsingularFactor (Fintype.card F) (activeBlocks w).card) := by
  classical
  let event (a : ι → Fin (n + 1) → F) := (slantMatrix label (finiteProfile a)).det = 0
  let e : {a : {a : ι → Fin (n + 1) → F // a p 0 = v} // event a.val} ≃
      {a : ι → Fin (n + 1) → F // a p 0 = v ∧ event a} :=
    { toFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold countWithTopValue
  rw [Fintype.card_congr e, card_condition_top (fun t => t p = v) event]
  push_cast
  change (∑ t : {t : ι → F // t p = v}, (countFixedTop label t.val : ℚ)) = _
  simp_rw [hf, ← Finset.mul_sum]
  let q : ℚ := Fintype.card F
  let k := (activeBlocks w).card
  let T := {t : ι → F // t p = v}
  let P : T → Prop := fun t => ∀ b ∈ activeBlocks w, t.val b = 0
  have hs := sum_ite_card P 1 (1 - nonsingularFactor q k)
  have hs' : (∑ t : T, if ∀ b ∈ activeBlocks w, t.val b = 0 then 1
        else 1 - nonsingularFactor q k) =
      (Fintype.card T : ℚ) * (1 - nonsingularFactor q k) +
        (Fintype.card {t : T // ∀ b ∈ activeBlocks w, t.val b = 0} : ℚ) *
          (1 - (1 - nonsingularFactor q k)) := by
    convert hs using 3
    apply congrArg (fun n : ℕ => (n : ℚ))
    congr 1
    exact Subsingleton.elim _ _
  rw [hs']
  dsimp only [T]
  rw [card_top_value, card_top_value_and_zero _ p v hv]
  push_cast
  have ha (g : ℚ) : 1 - (1 - g) = g := by ring
  rw [ha]

end AnzisTwoStaircaseSchurVanishing
