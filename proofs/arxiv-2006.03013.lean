import OMAStatements.S_arxiv_2006_03013
import Mathlib

open OMA.S_arxiv_2006_03013

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_03013.main := by
  intro H M _ _ _ e he
  let E := (rightMul e).range
  let u : E := ⟨e, ⟨1, one_mul e⟩⟩
  have eu : e • u = u := by
    apply Subtype.ext
    exact he
  have fixed (m : idemImage (M := M) e) : e • (m : M) = m := by
    obtain ⟨x, hx⟩ := m.property
    change e • x = (m : M) at hx
    rw [← hx, ← mul_smul, he]
  let ev : (E →ₗ[H] M) → idemImage (M := M) e := fun g =>
    ⟨g u, ⟨g u, by
      change e • g u = g u
      rw [← g.map_smul, eu]⟩⟩
  let inv : idemImage (M := M) e → (E →ₗ[H] M) := fun m =>
    { toFun := fun y => (y : H) • (m : M)
      map_add' := by intro a b; exact add_smul (a : H) (b : H) (m : M)
      map_smul' := by intro a b; exact mul_smul a (b : H) (m : M) }
  have left : ∀ g, inv (ev g) = g := by
    intro g
    apply LinearMap.ext
    intro y
    change (y : H) • g u = g y
    rw [← g.map_smul]
    congr 1
    apply Subtype.ext
    obtain ⟨a, ha⟩ := y.property
    change a * e = (y : H) at ha
    change (y : H) * e = (y : H)
    rw [← ha, mul_assoc, he]
  have right : ∀ m, ev (inv m) = m := by
    intro m
    apply Subtype.ext
    exact fixed m
  refine ⟨{ toFun := ev, invFun := inv, left_inv := left, right_inv := right,
            map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro g h
    apply Subtype.ext
    rfl
  · intro n g
    apply Subtype.ext
    rfl
  · intro g
    rfl
