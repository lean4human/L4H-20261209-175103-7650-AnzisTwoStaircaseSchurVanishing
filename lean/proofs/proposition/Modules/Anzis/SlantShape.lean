import Anzis.SlantBlocks
import Mathlib.Logic.Equiv.Fin.Basic

namespace AnzisTwoStaircaseSchurVanishing

/-- A square matrix has exactly the consecutive columns specified by its block widths. -/
def hasWidths {ι : Type*} {n : ℕ} (label : Fin n → ι × ℕ) (w : ι → ℕ) : Prop :=
  Function.Injective label ∧ ∀ b d, (∃ c, label c = (b, d)) ↔ d < w b

theorem aligned_columns {ι : Type*} {n : ℕ} {label : Fin n → ι × ℕ} {w : ι → ℕ}
    (h : hasWidths label w) (pivot target : ι) (hw : w target ≤ w pivot) :
    ∃ source : Fin n → Fin n, ∀ j, (label j).1 = target →
      label (source j) = (pivot, (label j).2) := by
  classical
  have exists_source (j : Fin n) (hj : (label j).1 = target) :
      ∃ c, label c = (pivot, (label j).2) := by
    apply (h.2 pivot _).2
    apply lt_of_lt_of_le _ hw
    apply (h.2 target _).1
    exact ⟨j, Prod.ext hj rfl⟩
  exact ⟨fun j => if hj : (label j).1 = target then Classical.choose (exists_source j hj) else j,
    fun j hj => by simpa [hj] using Classical.choose_spec (exists_source j hj)⟩

theorem hasWidths_minor {ι : Type*} [DecidableEq ι] {n : ℕ}
    {label : Fin (n+1) → ι × ℕ} {w : ι → ℕ} (h : hasWidths label w)
    (pivot : ι) (j : Fin (n+1)) (hj : label j = (pivot, 0)) :
    hasWidths (minorLabel label j pivot) (fun b => if b = pivot then w b - 1 else w b) := by
  have hlt (c : Fin (n+1)) : (label c).2 < w (label c).1 :=
    (h.2 _ _).1 ⟨c, rfl⟩
  have hpos (c : Fin n) (hc : (label (j.succAbove c)).1 = pivot) :
      0 < (label (j.succAbove c)).2 := by
    by_contra! hc0
    exact Fin.succAbove_ne j c (h.1 ((Prod.ext hc (Nat.eq_zero_of_le_zero hc0)).trans hj.symm))
  constructor
  · intro c d hcd
    apply j.succAbove_right_injective
    apply h.1
    have hb := congrArg Prod.fst hcd
    have hv := congrArg Prod.snd hcd
    change (label (j.succAbove c)).1 = (label (j.succAbove d)).1 at hb
    apply Prod.ext hb
    by_cases hp : (label (j.succAbove c)).1 = pivot
    · have hp' := hb.symm.trans hp
      simp only [minorLabel, hp, hp', ite_true] at hv
      have hc := hpos c hp
      have hd := hpos d hp'
      omega
    · have hp' : (label (j.succAbove d)).1 ≠ pivot := fun hh => hp (hb.trans hh)
      simpa only [minorLabel, hp, hp', ite_false] using hv
  · intro b d
    by_cases hb : b = pivot
    · subst b
      simp only [ite_true]
      constructor
      · rintro ⟨c, hc⟩
        have hp : (label (j.succAbove c)).1 = pivot := congrArg Prod.fst hc
        have hd : (label (j.succAbove c)).2 - 1 = d := by
          simpa only [minorLabel, hp, ite_true] using congrArg Prod.snd hc
        have hw := hlt (j.succAbove c)
        rw [hp] at hw
        have hz := hpos c hp
        omega
      · intro hd
        obtain ⟨c, hc⟩ := (h.2 pivot (d+1)).2 (by omega)
        have hne : c ≠ j := by
          intro he
          subst c
          have hz := congrArg Prod.snd (hc.symm.trans hj)
          change d + 1 = 0 at hz
          omega
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := c) (y := j) hne
        exact ⟨i, by simp [minorLabel, hi, hc]⟩
    · simp only [hb, ite_false]
      constructor
      · rintro ⟨c, hc⟩
        have hbc : (label (j.succAbove c)).1 = b := congrArg Prod.fst hc
        have ht : (label (j.succAbove c)).1 ≠ pivot := hbc ▸ hb
        have hv : (label (j.succAbove c)).2 = d := by
          simpa only [minorLabel, ht, ite_false] using congrArg Prod.snd hc
        exact (h.2 b d).1 ⟨_, Prod.ext hbc hv⟩
      · intro hd
        obtain ⟨c, hc⟩ := (h.2 b d).2 hd
        have hne : c ≠ j := fun he => hb (congrArg Prod.fst (hc.symm.trans (he ▸ hj)))
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := c) (y := j) hne
        exact ⟨i, by simp [minorLabel, hi, hc, hb]⟩

end AnzisTwoStaircaseSchurVanishing
