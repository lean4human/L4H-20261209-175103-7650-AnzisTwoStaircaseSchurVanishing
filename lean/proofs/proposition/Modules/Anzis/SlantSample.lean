import Anzis.SlantCoordinates
import Anzis.SlantBlocks

namespace AnzisTwoStaircaseSchurVanishing

/-- Group the coefficients by their residues modulo three, including the fixed coefficient at zero. -/
def residueSample {F : Type*} [Field F] (n : ℕ) :
    (Fin (3 * (n + 1) - 1) → F) ≃
      {a : Fin (n + 1) → Fin 3 → F // a 0 2 = 1} where
  toFun h := ⟨fun d b => coefficient h (3 * (d.val : ℤ) + (2 - (b.val : ℤ))), rfl⟩
  invFun a i :=
    a.val ⟨(i.val + 1) / 3, by have := i.isLt; omega⟩
      ⟨2 - (i.val + 1) % 3, by omega⟩
  left_inv h := by
    funext i
    have hie := i.isLt
    have hk : (3 * (((i.val + 1) / 3 : ℕ) : ℤ) +
        (2 - ((2 - (i.val + 1) % 3 : ℕ) : ℤ))) = (i.val : ℤ) + 1 := by omega
    simp only [hk, coefficient]
    split
    · omega
    · split
      · congr
      · omega
  right_inv a := by
    apply Subtype.ext
    funext d b
    let k : ℤ := 3 * (d.val : ℤ) + (2 - (b.val : ℤ))
    have hd := d.isLt
    have hb := b.isLt
    change coefficient (fun i => a.val ⟨(i.val + 1) / 3, by have := i.isLt; omega⟩
      ⟨2 - (i.val + 1) % 3, by omega⟩) k = a.val d b
    by_cases hk : k = 0
    · have he : d = 0 := by apply Fin.ext; change d.val = 0; dsimp [k] at hk; omega
      have hb2 : b = 2 := by apply Fin.ext; change b.val = 2; dsimp [k] at hk; omega
      subst d
      subst b
      simpa [hk, coefficient] using a.property.symm
    · have hr : 0 < k ∧ k.toNat ≤ 3 * (n + 1) - 1 := by dsimp [k] at *; omega
      rw [coefficient, ite_eq_right hk, dite_eq_left hr]
      have hfirst (h : (k.toNat - 1 + 1) / 3 < n + 1) :
          (⟨(k.toNat - 1 + 1) / 3, h⟩ : Fin (n + 1)) = d := by
        apply Fin.ext
        dsimp [k] at *
        omega
      have hsecond (h : 2 - (k.toNat - 1 + 1) % 3 < 3) :
          (⟨2 - (k.toNat - 1 + 1) % 3, h⟩ : Fin 3) = b := by
        apply Fin.ext
        dsimp [k] at *
        omega
      simp only [hfirst, hsecond]

end AnzisTwoStaircaseSchurVanishing
