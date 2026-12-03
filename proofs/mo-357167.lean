import OMAStatements.S_mo_357167
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_357167.main := by
  intro R _ d A h1 h2
  have key : ∀ x, d (d x + A * x) + A * (d x + A * x) = (d A + A * A) * x := by
    intro x
    rw [map_add, h1, h2, mul_add, ← mul_assoc, add_mul]
    noncomm_ring
  refine ⟨key, ⟨fun h => ?_, fun h x => ?_⟩⟩
  · have := key 1
    have h' : d (d 1 + A * 1) + A * (d 1 + A * 1) = 0 := h 1
    rw [h'] at this
    simpa using this.symm
  · show d (d x + A * x) + A * (d x + A * x) = 0
    rw [key, h, zero_mul]
