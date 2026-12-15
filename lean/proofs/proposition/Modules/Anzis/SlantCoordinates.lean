import Target
import Mathlib.Data.Fin.Rev

namespace AnzisTwoStaircaseSchurVanishing

/-- Write rows and columns in descending order of their original indices.
    In each block, columns now count from the right. -/
noncomputable def reflectedMatrix {F : Type*} (a : ℤ → F) (n : ℕ) :
    Matrix (Fin n) (Fin n) F :=
  fun r c => a (3 * ((r.val : ℤ) - ((c.val / 3 : ℕ) : ℤ)) + (2 - (c.val % 3 : ℤ)))

theorem det_reflectedMatrix {F : Type*} [Field F] (a : ℤ → F) (n : ℕ) :
    (reflectedMatrix a n).det = jacobiTrudiDet a n := by
  let M : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j : Fin n => a (2 * (n : ℤ) - 3 * (i.val : ℤ) + (j.val : ℤ))
  have hm : reflectedMatrix a n = M.submatrix Fin.revPerm Fin.revPerm := by
    ext r c
    change a (3 * ((r.val : ℤ) - ((c.val / 3 : ℕ) : ℤ)) + (2 - (c.val % 3 : ℤ))) =
      a (2 * (n : ℤ) - 3 * (r.rev.val : ℤ) + (c.rev.val : ℤ))
    congr 1
    have hr := r.isLt
    have hc := c.isLt
    simp only [Fin.val_rev]
    omega
  rw [hm, Matrix.det_submatrix_equiv_self]
  rfl

theorem reflectedMatrix_below_diagonal {F : Type*} [Field F] {n : ℕ}
    (h : Fin (3 * n - 1) → F) (r c : Fin n) (hr : r.val < c.val / 3) :
    reflectedMatrix (coefficient h) n r c = 0 := by
  have hk : 3 * ((r.val : ℤ) - ((c.val / 3 : ℕ) : ℤ)) + (2 - (c.val % 3 : ℤ)) < 0 := by
    omega
  change coefficient h (3 * ((r.val : ℤ) - ((c.val / 3 : ℕ) : ℤ)) + (2 - (c.val % 3 : ℤ))) = 0
  simp only [coefficient, ne_of_lt hk, ite_false, not_lt_of_ge (le_of_lt hk), false_and, dite_false]

theorem reflectedMatrix_on_diagonal {F : Type*} [Field F] {n : ℕ}
    (h : Fin (3 * n - 1) → F) (r c : Fin n) (hr : r.val = c.val / 3) :
    reflectedMatrix (coefficient h) n r c = coefficient h (2 - (c.val % 3 : ℤ)) := by
  simp [reflectedMatrix, hr]

end AnzisTwoStaircaseSchurVanishing
