import OMAStatements.S_oeis_a213340
import Mathlib

open OMA.S_oeis_a213340 in
theorem OMA.solution : type_of% @OMA.S_oeis_a213340.main := by
  intro k t
  have h1 : (0 : ℚ) < (esValue k t : ℚ) := by unfold esValue; positivity
  have h2 : (0 : ℚ) < (middleFactor k t : ℚ) := by unfold middleFactor; positivity
  refine ⟨by unfold esValue; omega, by unfold middleFactor; omega, ?_⟩
  have h3 : (0 : ℚ) < 2 * (k : ℚ) + 1 := by positivity
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  simp only [esValue, middleFactor]
  push_cast
  ring
