import OMAStatements.S_mo_414822
import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_414822 in
theorem OMA.solution : type_of% @OMA.S_mo_414822.main := by
  intro C _ I K _ H
  refine ⟨{ toFun := fun t => t.val _ (Pi.π K), invFun := fun c => ⟨fun X a => H.map (Pi.lift a).op c, ?_⟩, left_inv := ?_, right_inv := ?_ }, fun t => rfl, fun c X a => rfl⟩
  · intro X Y f a
    have : Pi.lift (fun i => f ≫ a i) = f ≫ Pi.lift a := by ext; simp
    simp only [this, op_comp, FunctorToTypes.map_comp_apply]
  · intro t
    apply Subtype.ext
    funext X a
    have h := t.property X _ (Pi.lift a) (Pi.π K)
    simp only [Pi.lift_π] at h
    simpa using h.symm
  · intro c
    have : Pi.lift (Pi.π K) = 𝟙 _ := by ext; simp
    simp [this]
