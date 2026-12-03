import OMAStatements.S_mo_369438
import Mathlib

open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369438.main) := by
  intro h
  obtain ⟨e⟩ := h ℤ ℤ LinearMap.id
  have hr : LinearMap.range ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).lTensor ℤ) = ⊤ := by
    rw [LinearMap.lTensor_id]; exact LinearMap.range_id
  have hs : Subsingleton ((ℤ ⊗[ℤ] ℤ) ⧸ LinearMap.range ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).lTensor ℤ)) := by
    rw [hr]; infer_instance
  have h1 : (TensorProduct.lid ℤ ℤ) (e (e.symm ((TensorProduct.lid ℤ ℤ).symm 1))) = 1 := by simp
  have h0 : e.symm ((TensorProduct.lid ℤ ℤ).symm 1) = 0 := Subsingleton.elim _ _
  rw [h0] at h1
  simp at h1
