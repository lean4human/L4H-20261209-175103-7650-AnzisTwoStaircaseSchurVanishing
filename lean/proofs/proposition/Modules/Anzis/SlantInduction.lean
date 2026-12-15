import Anzis.SlantProbability
import Mathlib.Data.Finset.Max

namespace AnzisTwoStaircaseSchurVanishing

theorem activeBlocks_nonempty {ι : Type*} [Fintype ι] {n : ℕ}
    {label : Fin (n + 1) → ι × ℕ} {w : ι → ℕ} (h : hasWidths label w) :
    (activeBlocks w).Nonempty := by
  refine ⟨(label 0).1, (mem_activeBlocks w _).2 ?_⟩
  have hs : (label 0).2 < w (label 0).1 := (h.2 _ _).1 ⟨0, rfl⟩
  omega

open scoped Classical in
theorem activeBlocks_minor {ι : Type*} [Fintype ι] (w : ι → ℕ) (pivot : ι) :
    activeBlocks (fun b => if b = pivot then w b - 1 else w b) =
      if 1 < w pivot then activeBlocks w else (activeBlocks w).erase pivot := by
  ext b
  by_cases h : b = pivot
  · subst b
    by_cases hw : 1 < w pivot
    · simp [hw, show 0 < w pivot by omega, show 0 < w pivot - 1 by omega]
    · simp [hw, show ¬0 < w pivot - 1 by omega]
  · by_cases hw : 1 < w pivot <;> simp [hw, h]

theorem pivot_count_arithmetic (q : ℚ) (hq : q ≠ 0) {n a k : ℕ}
    (ha : 0 < a) (hk : 0 < k) (kept : Prop) [Decidable kept]
    (hroom : ¬ kept → k + 1 ≤ a) :
    (q ^ (n * a) *
      (q ^ (a - 1) * (1 - nonsingularFactor q k) +
        (if kept then 0 else q ^ (a - (k + 1))) * nonsingularFactor q k)) * q =
      q ^ ((n + 1) * a) * (1 - nonsingularFactor q (if kept then k else k + 1)) := by
  have hpow : q ^ (n * a) * q ^ (a - 1) * q = q ^ ((n + 1) * a) := by
    rw [← pow_add, ← pow_succ]
    congr 1
    rw [Nat.succ_mul]
    omega
  by_cases h : kept
  · rw [ite_eq_left h, ite_eq_left h, zero_mul, add_zero, ← hpow]
    ring
  · have hr := hroom h
    rw [ite_eq_right h, ite_eq_right h, nonsingularFactor_succ q hk, ← hpow]
    have hqpow : q ^ (a - (k + 1)) * q ^ k = q ^ (a - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [← hqpow]
    field_simp [hq]
    ring


open scoped Classical in
private theorem one_column_count {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (label : Fin 1 → ι × ℕ) (w : ι → ℕ) (h : hasWidths label w)
    (t : ι → F) (ht : ¬ ∀ b ∈ activeBlocks w, t b = 0) :
    countFixedTop label t = 0 ∧ (activeBlocks w).card = 1 := by
  have hcol : ∀ b ∈ activeBlocks w, label 0 = (b, 0) := by
    intro b hb
    obtain ⟨c, hc⟩ := (h.2 b 0).2 ((mem_activeBlocks w _).1 hb)
    exact (Subsingleton.elim c 0 : c = 0) ▸ hc
  have hactive : activeBlocks w = {(label 0).1} := by
    ext b
    constructor
    · intro hb
      simpa using (congrArg Prod.fst (hcol b hb)).symm
    · have hn := activeBlocks_nonempty h
      obtain ⟨a, ha⟩ := hn
      intro hb
      have hb' : b = (label 0).1 := Finset.mem_singleton.mp hb
      have ha' : (label 0).1 = a := congrArg Prod.fst (hcol a ha)
      exact (hb'.trans ha').symm ▸ ha
  constructor
  · push Not at ht
    obtain ⟨b, hb, htb⟩ := ht
    unfold countFixedTop
    letI : IsEmpty {a : {a : ι → Fin 1 → F // ∀ b, a b 0 = t b} //
        (slantMatrix label (finiteProfile a.val)).det = 0} :=
      ⟨fun a => htb (by simpa [Matrix.det_fin_one, slantMatrix, hcol b hb,
        finiteProfile_top, a.val.property] using a.property)⟩
    exact Fintype.card_of_isEmpty
  · simp [hactive]

open scoped Classical in
theorem count_fixed_top_formula {F ι : Type*} [Field F] [Fintype F] [Fintype ι] (n : ℕ)
    (label : Fin (n + 1) → ι × ℕ) (w : ι → ℕ) (h : hasWidths label w) (t : ι → F) :
    (countFixedTop label t : ℚ) =
      (Fintype.card F : ℚ) ^ (n * Fintype.card ι) *
        (if ∀ b ∈ activeBlocks w, t b = 0 then 1
         else 1 - nonsingularFactor (Fintype.card F) (activeBlocks w).card) := by
  classical
  induction n generalizing w t with
  | zero =>
    by_cases hz : ∀ b ∈ activeBlocks w, t b = 0
    · rw [count_zero_first_row label w h t (by simpa using hz), ite_eq_left hz]
      simp
    · obtain ⟨he, hc⟩ := one_column_count label w h t hz
      rw [ite_eq_right hz]
      simp [he, hc, nonsingularFactor]
  | succ n ih =>
    by_cases hz : ∀ b ∈ activeBlocks w, t b = 0
    · rw [count_zero_first_row label w h t (by simpa using hz), ite_eq_left hz]
      simp
    · rw [ite_eq_right hz]
      let candidates := (activeBlocks w).filter fun b => t b ≠ 0
      have hne : candidates.Nonempty := by
        push Not at hz
        obtain ⟨b, hb, ht⟩ := hz
        exact ⟨b, Finset.mem_filter.mpr ⟨hb, ht⟩⟩
      obtain ⟨pivot, hpm, hmax⟩ := Finset.exists_max_image candidates w hne
      have hpact : pivot ∈ activeBlocks w := (Finset.mem_filter.mp hpm).1
      have hp : t pivot ≠ 0 := (Finset.mem_filter.mp hpm).2
      have hpw : 0 < w pivot := (mem_activeBlocks w _).1 hpact
      let cleared := zeroedTop t (Finset.univ.erase pivot)
      have hclear : ∀ b, b ≠ pivot → cleared b = 0 := by
        intro b hb
        simp [cleared, zeroedTop, hb]
      have hpclear : cleared pivot = t pivot := by simp [cleared, zeroedTop]
      have hcount : countFixedTop label cleared = countFixedTop label t := by
        apply count_zeroed_top label w h t pivot hp _ (by simp)
        intro b _ hb
        by_cases ha : b ∈ activeBlocks w
        · exact hmax b (Finset.mem_filter.mpr ⟨ha, hb⟩)
        · have hb0 : w b = 0 := by simpa using ha
          simp [hb0]
      obtain ⟨j, hj⟩ := (h.2 pivot 0).2 hpw
      let nextLabel := minorLabel label j pivot
      let nextWidths (b : ι) := if b = pivot then w b - 1 else w b
      have hnext : hasWidths nextLabel nextWidths := hasWidths_minor h pivot j hj
      have hminor : countFixedTop label cleared = countWithTopValue nextLabel pivot (cleared pivot) *
          Fintype.card F :=
        count_fixed_top_minor label j pivot hj (fun i hi => h.1 (hi.trans hj.symm)) cleared hclear
          (hpclear.symm ▸ hp)
      have hclosed := count_with_top_value_of_fixed nextLabel nextWidths pivot (t pivot) hp
        (fun u => ih nextLabel nextWidths hnext u)
      rw [← hcount, hminor, hpclear, Nat.cast_mul, hclosed]
      have hkept : pivot ∈ activeBlocks nextWidths ↔ 1 < w pivot := by
        simp [nextWidths]
      have hnext_pos : 0 < (activeBlocks nextWidths).card :=
        Finset.card_pos.mpr (activeBlocks_nonempty hnext)
      let q : ℚ := Fintype.card F
      have hq : q ≠ 0 := by
        dsimp [q]
        exact_mod_cast (Fintype.card_pos (α := F)).ne'
      have hi : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨pivot⟩
      have hc : (activeBlocks w).card =
          if pivot ∈ activeBlocks nextWidths then (activeBlocks nextWidths).card
          else (activeBlocks nextWidths).card + 1 := by
        by_cases hkeep : pivot ∈ activeBlocks nextWidths
        · simp only [hkeep, ite_true]
          rw [show activeBlocks nextWidths = activeBlocks w by
            simp only [nextWidths, activeBlocks_minor, hkept.mp hkeep, ite_true]]
        · have hk : ¬ 1 < w pivot := fun hs => hkeep (hkept.mpr hs)
          simp only [hkeep, ite_false]
          rw [show activeBlocks nextWidths = (activeBlocks w).erase pivot by
            simp [nextWidths, activeBlocks_minor, hk]]
          exact (Finset.card_erase_add_one hpact).symm
      rw [hc]
      apply pivot_count_arithmetic q hq hi hnext_pos
      intro hnot
      simpa [hnot] using hc.symm.le.trans (Finset.card_le_univ (activeBlocks w))

end AnzisTwoStaircaseSchurVanishing
