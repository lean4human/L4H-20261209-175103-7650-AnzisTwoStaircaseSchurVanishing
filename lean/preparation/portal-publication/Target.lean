import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

universe u

def AnzisTwoStaircaseSchurVanishing.coefficient {F : Type u} [Field F] {n : ℕ}
    (h : Fin (3 * n - 1) → F) (k : ℤ) : F :=
  if k = 0 then 1
  else if hk : 0 < k ∧ k.toNat ≤ 3 * n - 1 then
    h ⟨k.toNat - 1, by omega⟩
  else 0

noncomputable def AnzisTwoStaircaseSchurVanishing.jacobiTrudiDet
    {F : Type u} [Field F] (a : ℤ → F) (n : ℕ) : F :=
  (Matrix.of fun i j : Fin n => a (2 * (n : ℤ) - 3 * (i.val : ℤ) + (j.val : ℤ))).det

open scoped Classical in
noncomputable def wishpool_target_prop : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 2 ≤ n →
    let q := Fintype.card F
    Fintype.card {h : Fin (3 * n - 1) → F //
      AnzisTwoStaircaseSchurVanishing.jacobiTrudiDet
        (AnzisTwoStaircaseSchurVanishing.coefficient (n := n) h) n = 0} =
      q ^ (3 * n - 4) * (q ^ 2 + q - 1)
