import OMAStatements.S_mo_290345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290345.main := by
  intro n hn
  let i : Fin n := ⟨0, hn⟩
  refine ⟨fun z => z i, ?_, ?_, ?_⟩
  · exact differentiable_apply i
  · refine ⟨fun _ => 0, fun _ => 1, ?_⟩
    exact zero_ne_one
  · intro r hr
    ext z
    constructor
    · exact fun hz => hz.1
    · intro hz
      refine ⟨hz, ?_⟩
      intro w hw
      change ‖w i‖ ≤ ‖z i‖
      rw [hz i]
      exact hw i
