import Target
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

open AnzisTwoStaircaseSchurVanishing

namespace AnzisTwoStaircaseSchurVanishing

private theorem det_two {F : Type*} [Field F] (h : Fin 5 → F) :
    jacobiTrudiDet (coefficient (n := 2) h) 2 = h 3 * h 1 - h 4 * h 0 := by
  rw [jacobiTrudiDet, Matrix.det_fin_two]
  norm_num [coefficient]

private abbrev SingularTwo (F : Type*) [Field F] :=
  {h : Fin 5 → F // h 3 * h 1 = h 4 * h 0}

private abbrev Nonzero (F : Type*) [Zero F] := {x : F // x ≠ 0}

private noncomputable def splitVariables (F : Type*) [Field F] :
    SingularTwo F ≃ ((Nonzero F × F × F × F) ⊕
      ((Nonzero F × F × F) ⊕ (F × F × F))) := by
  classical
  let encode (h : SingularTwo F) :
      (Nonzero F × F × F × F) ⊕ ((Nonzero F × F × F) ⊕ (F × F × F)) :=
    if h0 : h.1 0 = 0 then
      if h1 : h.1 1 = 0 then
        Sum.inr (Sum.inr (h.1 2, h.1 3, h.1 4))
      else Sum.inr (Sum.inl (⟨h.1 1, h1⟩, h.1 2, h.1 4))
    else Sum.inl (⟨h.1 0, h0⟩, h.1 1, h.1 2, h.1 3)
  let decode :
      (Nonzero F × F × F × F) ⊕ ((Nonzero F × F × F) ⊕ (F × F × F)) →
      SingularTwo F
    | .inl (a, b, c, d) => ⟨![a.1, b, c, d, d * b / a.1], by
        exact (div_mul_cancel₀ _ a.2).symm⟩
    | .inr (.inl (b, c, e)) => ⟨![0, b.1, c, 0, e], by simp⟩
    | .inr (.inr (c, d, e)) => ⟨![0, 0, c, d, e], by simp⟩
  refine ⟨encode, decode, ?_, ?_⟩
  · intro h
    have hx := h.2
    by_cases h0 : h.1 0 = 0
    · by_cases h1 : h.1 1 = 0
      · simp only [encode, h0, h1, dite_true, decode]
        apply Subtype.ext
        funext i
        fin_cases i <;> simp [h0, h1]
      · have h3 : h.1 3 = 0 := by
          rw [h0, mul_zero, mul_eq_zero] at hx
          exact hx.resolve_right h1
        simp only [encode, h0, h1, dite_true, dite_false, decode]
        apply Subtype.ext
        funext i
        fin_cases i <;> simp [h0, h3]
    · have h4 : h.1 3 * h.1 1 / h.1 0 = h.1 4 := (div_eq_iff h0).2 hx
      simp only [encode, h0, dite_false, decode]
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [h4]
  · intro s
    rcases s with ⟨a, b, c, d⟩ | (⟨b, c, e⟩ | ⟨c, d, e⟩)
    · simp [encode, decode, a.2]
    · simp [encode, decode, b.2]
    · simp [encode, decode]

open scoped Classical in
theorem two_part_count (F : Type*) [Field F] [Fintype F] :
    Fintype.card {h : Fin 5 → F //
      jacobiTrudiDet (coefficient (n := 2) h) 2 = 0} =
      Fintype.card F ^ 2 * (Fintype.card F ^ 2 + Fintype.card F - 1) := by
  let q := Fintype.card F
  let e : {h : Fin 5 → F // jacobiTrudiDet (coefficient (n := 2) h) 2 = 0} ≃
      SingularTwo F := Equiv.subtypeEquivRight (fun h => by rw [det_two, sub_eq_zero])
  have hq : 1 ≤ q := Fintype.card_pos
  have card_nonzero : Fintype.card (Nonzero F) = q - 1 := by
    simp [Nonzero, q]
  rw [Fintype.card_congr (e.trans (splitVariables F))]
  simp only [Fintype.card_sum, Fintype.card_prod, card_nonzero]
  change (q - 1) * (q * (q * q)) + ((q - 1) * (q * q) + q * (q * q)) =
    q ^ 2 * (q ^ 2 + q - 1)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq
  rw [hk]
  rw [show 1 + k - 1 = k by omega, show (1 + k) ^ 2 + (1 + k) - 1 = (1 + k) ^ 2 + k by omega]
  ring

end AnzisTwoStaircaseSchurVanishing
