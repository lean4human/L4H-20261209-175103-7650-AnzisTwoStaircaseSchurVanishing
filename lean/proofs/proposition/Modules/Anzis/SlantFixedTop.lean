import Anzis.SlantEliminationCount
import Anzis.SlantPivotCount
import Anzis.SlantShape
import Anzis.SlantConditioning

namespace AnzisTwoStaircaseSchurVanishing

open scoped Classical in
noncomputable def countFixedTop {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {n : ℕ}
    (label : Fin (n + 1) → ι × ℕ) (t : ι → F) : ℕ :=
  Fintype.card
    {a : {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = t b} //
      (slantMatrix label (finiteProfile a.val)).det = 0}

def zeroedTop {F ι : Type*} [Zero F] [DecidableEq ι] (t : ι → F) (s : Finset ι) : ι → F :=
  fun b => if b ∈ s then 0 else t b

open scoped Classical in
theorem count_zeroed_top {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {n : ℕ}
    (label : Fin (n + 1) → ι × ℕ) (w : ι → ℕ) (h : hasWidths label w) (t : ι → F)
    (pivot : ι) (hp : t pivot ≠ 0) (s : Finset ι) (hpn : pivot ∉ s)
    (hw : ∀ b ∈ s, t b ≠ 0 → w b ≤ w pivot) :
    countFixedTop label (zeroedTop t s) = countFixedTop label t := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show zeroedTop t ∅ = t by funext b; simp [zeroedTop]]
  | @insert b s hb ih =>
    have hbp : b ≠ pivot := fun e => hpn (e ▸ Finset.mem_insert_self b s)
    have hpns : pivot ∉ s := fun hp' => hpn (Finset.mem_insert_of_mem hp')
    have hi := ih hpns (fun c hc => hw c (Finset.mem_insert_of_mem hc))
    by_cases hz : t b = 0
    · have heq : zeroedTop t (insert b s) = zeroedTop t s := by
        funext c
        by_cases hc : c = b
        · subst c
          simp [zeroedTop, hb, hz]
        · simp [zeroedTop, hc]
      rw [heq, hi]
    · obtain ⟨source, hsource⟩ := aligned_columns h pivot b (hw b (Finset.mem_insert_self b s) hz)
      have ht : zeroedTop t s pivot ≠ 0 := by simpa [zeroedTop, hpns] using hp
      have hfix := count_fixed_top_eliminate label (zeroedTop t s) pivot b hbp.symm ht source hsource
      have heq : topAfterElimination (zeroedTop t s) b = zeroedTop t (insert b s) := by
        funext c
        by_cases hc : c = b
        · subst c
          simp [topAfterElimination, zeroedTop]
        · simp [topAfterElimination, zeroedTop, hc]
      change countFixedTop label (zeroedTop t s) =
        countFixedTop label (topAfterElimination (zeroedTop t s) b) at hfix
      rw [← heq, ← hfix, hi]

open scoped Classical in
theorem count_zero_first_row {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {n : ℕ}
    (label : Fin (n + 1) → ι × ℕ) (w : ι → ℕ) (h : hasWidths label w)
    (t : ι → F) (ht : ∀ b, 0 < w b → t b = 0) :
    countFixedTop label t = Fintype.card F ^ (n * Fintype.card ι) := by
  rw [← card_fixed_top t]
  unfold countFixedTop
  let e : {a : {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = t b} //
      (slantMatrix label (finiteProfile a.val)).det = 0} ≃
      {a : ι → Fin (n + 1) → F // ∀ b, a b 0 = t b} :=
    { toFun := Subtype.val
      invFun := fun a => ⟨a, by
        rw [Matrix.det_succ_row_zero]
        apply Finset.sum_eq_zero
        intro c _
        by_cases hc : (label c).2 = 0
        · have hw : 0 < w (label c).1 := by
            apply (h.2 _ 0).1
            exact ⟨c, Prod.ext rfl hc⟩
          have ha : slantMatrix label (finiteProfile a.val) 0 c = 0 := by
            simpa [slantMatrix, hc, finiteProfile_top, a.property] using ht _ hw
          simp [ha]
        · simp [first_row_support label (finiteProfile a.val) (finiteProfile_negative a.val) c hc]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

end AnzisTwoStaircaseSchurVanishing
