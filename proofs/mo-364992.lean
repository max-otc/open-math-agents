import OMAStatements.S_mo_364992
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hp : 0 < 1 - d^2/4 := by nlinarith
  have hs := Real.sqrt_pos.mpr hp
  have h2 := Real.sq_sqrt hp.le
  refine ⟨hs, ?_, ?_⟩
  · rintro ⟨h1, h3⟩
    have hx : x = d/2 := by
      have : d * (d - 2*x) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    subst hx
    refine ⟨rfl, ?_⟩
    have : (y - Real.sqrt (1-d^2/4)) * (y + Real.sqrt (1-d^2/4)) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rintro ⟨rfl, h | h⟩ <;> subst h <;> constructor <;> nlinarith
