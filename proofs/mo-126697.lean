import OMAStatements.S_mo_126697
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_126697.main := by
  intro p hp ⟨f⟩
  haveI := Fact.mk hp
  have h : f (p : ZMod p) = 0 := by simp
  rw [map_natCast] at h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd hp.pos h
  have h2 : p < p ^ 2 := by nlinarith [hp.two_le]
  omega
