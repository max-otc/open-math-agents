import OMAStatements.S_mo_226500
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226500.main) := by
  rintro ⟨q, h⟩
  have := h ![-1,1,1,1]
  have h2 := sq_nonneg (q (fun i => ((![-1,1,1,1] : Fin 4 → ℤ) i : ℝ)))
  rw [this] at h2
  simp [Fin.prod_univ_four] at h2
  linarith
