import Target
import Anzis.SlantApplication

open AnzisTwoStaircaseSchurVanishing

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro F _ _ n hn
  cases n with
  | zero => omega
  | succ n =>
    by_cases h : n = 1
    · subst n
      exact two_part_count F
    · exact residue_count_ge_three n (by omega)
