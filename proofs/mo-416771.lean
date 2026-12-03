import OMAStatements.S_mo_416771
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_416771.main := by
  intro α _ _ a b ha hab
  refine ⟨fun x => x ⊔ a, ?_, fun x => rfl, ?_, ?_, ?_, ?_⟩
  · intro d hne hd s hs
    refine ⟨?_, ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      exact sup_le_sup_right (hs.1 hx) a
    · intro u hu
      have : ∀ x ∈ d, x ≤ u := fun x hx => le_trans le_sup_left (hu ⟨x, hx, rfl⟩)
      obtain ⟨x, hx⟩ := hne
      exact sup_le (hs.2 this) (le_trans le_sup_right (hu ⟨x, hx, rfl⟩))
  · simpa using ha.ne'
  · exact sup_eq_left.2 hab.le
  · exact ⟨⊥, b, by simpa [sup_eq_left.2 hab.le] using hab.ne⟩
  · exact ⟨⊥, by simpa using ha.ne'⟩
