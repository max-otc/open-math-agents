import OMAStatements.S_mo_355437
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  refine ⟨mul_neg_of_pos_of_neg hh (Real.log_neg (div_pos hh (hh.trans hn)) ((div_lt_one (hh.trans hn)).2 hn)), ?_⟩
  exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _
