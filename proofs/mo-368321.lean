import OMAStatements.S_mo_368321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hT hT'
  refine ⟨?_, ?_⟩
  · have := hT'.exp
    rw [hT] at this
    exact this
  · have := ((hf x).exp).mul hg
    refine this.congr_deriv ?_
    ring
