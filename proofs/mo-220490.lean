import OMAStatements.S_mo_220490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have expansion : (P + Q) * (P + Q) = (P + Q) + (P * Q + Q * P) := by
    rw [add_mul, mul_add, mul_add, hP, hQ]
    abel
  rw [expansion]
  simp
