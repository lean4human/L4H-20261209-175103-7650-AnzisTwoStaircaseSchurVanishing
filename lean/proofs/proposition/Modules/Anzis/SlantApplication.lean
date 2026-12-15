import Anzis.SlantInduction
import Anzis.SlantSample
import Anzis.BaseCase

namespace AnzisTwoStaircaseSchurVanishing

def residueLabel {n : ℕ} (c : Fin n) : Fin 3 × ℕ :=
  (⟨c.val % 3, by omega⟩, c.val / 3)

def residueWidths (n : ℕ) (b : Fin 3) : ℕ := (n + 2 - b.val) / 3

theorem residue_hasWidths (n : ℕ) : hasWidths (@residueLabel n) (residueWidths n) := by
  constructor
  · intro i j he
    have hp := congrArg (fun p : Fin 3 × ℕ => p.1.val) he
    have hn := congrArg Prod.snd he
    change i.val % 3 = j.val % 3 at hp
    change i.val / 3 = j.val / 3 at hn
    apply Fin.ext
    omega
  · intro b d
    have hb := b.isLt
    constructor
    · rintro ⟨c, hc⟩
      have hmod := congrArg (fun p : Fin 3 × ℕ => p.1.val) hc
      have hdiv := congrArg Prod.snd hc
      have hcn := c.isLt
      change c.val % 3 = b.val at hmod
      change c.val / 3 = d at hdiv
      unfold residueWidths
      omega
    · intro hd
      unfold residueWidths at hd
      refine ⟨⟨3 * d + b.val, by omega⟩, Prod.ext ?_ ?_⟩
      · apply Fin.ext
        change (3 * d + b.val) % 3 = b.val
        omega
      · change (3 * d + b.val) / 3 = d
        omega

theorem residue_active_all {n : ℕ} (hn : 3 ≤ n) :
    activeBlocks (residueWidths n) = Finset.univ := by
  ext b
  simp only [mem_activeBlocks, Finset.mem_univ, iff_true]
  have hb := b.isLt
  unfold residueWidths
  omega

def transposeSample {F : Type*} [Field F] (n : ℕ) :
    (Fin (3 * (n + 1) - 1) → F) ≃
      {a : Fin 3 → Fin (n + 1) → F // a 2 0 = 1} :=
  (residueSample n).trans
    { toFun := fun a => ⟨fun b d => a.val d b, a.property⟩
      invFun := fun a => ⟨fun d b => a.val b d, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem slant_eq_reflected {F : Type*} [Field F] {n : ℕ}
    (h : Fin (3 * (n + 1) - 1) → F) :
    slantMatrix (@residueLabel (n + 1)) (finiteProfile (transposeSample n h).val) =
      reflectedMatrix (coefficient h) (n + 1) := by
  ext r c
  let d : ℤ := (r.val : ℤ) - ((c.val / 3 : ℕ) : ℤ)
  let b : Fin 3 := ⟨c.val % 3, by omega⟩
  have hrd := r.isLt
  have hb := b.isLt
  change finiteProfile (transposeSample n h).val b d =
    coefficient h (3 * d + (2 - (b.val : ℤ)))
  by_cases hd : 0 ≤ d
  · have hn : d.toNat < n + 1 := by dsimp [d]; omega
    rw [finiteProfile, dite_eq_left ⟨hd, hn⟩]
    change coefficient h (3 * (d.toNat : ℤ) + (2 - (b.val : ℤ))) = _
    rw [Int.toNat_of_nonneg hd]
  · have hk : 3 * d + (2 - (b.val : ℤ)) < 0 := by omega
    rw [finiteProfile_negative _ _ _ (by omega : d < 0)]
    simp only [coefficient, ne_of_lt hk, ite_false, not_lt_of_ge (le_of_lt hk),
      false_and, dite_false]

theorem residue_singular_iff {F : Type*} [Field F] (n : ℕ)
    (h : Fin (3 * (n + 1) - 1) → F) :
    jacobiTrudiDet (coefficient h) (n + 1) = 0 ↔
      (slantMatrix (@residueLabel (n + 1)) (finiteProfile (transposeSample n h).val)).det = 0 := by
  have hdet := (congrArg Matrix.det (slant_eq_reflected h)).trans
    (det_reflectedMatrix (coefficient h) (n + 1))
  exact ⟨fun hz => hdet.trans hz, fun hz => hdet.symm.trans hz⟩

open scoped Classical in
theorem residue_singular_count {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    Fintype.card {h : Fin (3 * (n + 1) - 1) → F //
      jacobiTrudiDet (coefficient h) (n + 1) = 0} =
      countWithTopValue (@residueLabel (n + 1)) (2 : Fin 3) (1 : F) :=
  by
    let : DecidableEq (Fin 3) := Classical.decEq _
    let e : {h : Fin (3 * (n + 1) - 1) → F //
        jacobiTrudiDet (coefficient h) (n + 1) = 0} ≃
        {a : {a : Fin 3 → Fin (n + 1) → F // a 2 0 = 1} //
          (slantMatrix (@residueLabel (n + 1)) (finiteProfile a.val)).det = 0} :=
      (transposeSample n).subtypeEquiv (residue_singular_iff n)
    have hc := Fintype.card_congr e
    exact hc


open scoped Classical in
theorem residue_count_ge_three {F : Type*} [Field F] [Fintype F] (n : ℕ)
    (hn : 3 ≤ n + 1) :
    Fintype.card {h : Fin (3 * (n + 1) - 1) → F //
      jacobiTrudiDet (coefficient h) (n + 1) = 0} =
      Fintype.card F ^ (3 * (n + 1) - 4) *
        (Fintype.card F ^ 2 + Fintype.card F - 1) := by
  classical
  rw [residue_singular_count n]
  let w := residueWidths (n + 1)
  let label := @residueLabel (n + 1)
  have hf := count_with_top_value_of_fixed label w (2 : Fin 3) (1 : F) one_ne_zero
    (count_fixed_top_formula n label w (residue_hasWidths (n + 1)))
  have hact : activeBlocks w = Finset.univ := residue_active_all hn
  rw [hact] at hf
  simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, ite_true, zero_mul, add_zero] at hf
  let q : ℚ := Fintype.card F
  change (countWithTopValue label (2 : Fin 3) (1 : F) : ℚ) =
    q ^ (n * 3) * (q ^ 2 * (1 - nonsingularFactor q 3)) at hf
  have hqnat : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast (Nat.ne_of_gt hqnat)
  have hpoly : q ^ 3 * (1 - nonsingularFactor q 3) = q ^ 2 + q - 1 := by
    norm_num [nonsingularFactor, Finset.prod_range_succ]
    field_simp [hq]
    ring
  have he : n * 3 + 2 = (3 * (n + 1) - 4) + 3 := by omega
  rw [← mul_assoc, ← pow_add, he, pow_add, mul_assoc, hpoly] at hf
  have hle : 1 ≤ Fintype.card F ^ 2 + Fintype.card F := by omega
  apply (Nat.cast_inj (R := ℚ)).mp
  push_cast [Nat.cast_sub hle]
  exact hf

end AnzisTwoStaircaseSchurVanishing
