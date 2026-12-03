import OMAStatements.S_mo_355256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL k u v
  have hL' : L ≠ 0 := hL.ne'
  have hu : ∀ x, deriv u x = k * Real.cos (k * x) := by
    intro x
    have h : HasDerivAt (fun x => Real.sin (k * x)) (Real.cos (k * x) * (k * 1)) x :=
      ((hasDerivAt_id x).const_mul k).sin
    simp only [u]; rw [h.deriv]; ring
  have hv : ∀ x, deriv v x = -(k * Real.sin (k * x)) := by
    intro x
    have h : HasDerivAt (fun x => Real.cos (k * x)) (-Real.sin (k * x) * (k * 1)) x :=
      ((hasDerivAt_id x).const_mul k).cos
    simp only [v]; rw [h.deriv]; ring
  have hkL : k * L = Real.pi := by simp only [k]; field_simp
  have hkL2 : k * (L / 2) = Real.pi / 2 := by simp only [k]; field_simp
  have hu' : deriv u = fun x => k * Real.cos (k * x) := funext hu
  have hv' : deriv v = fun x => -(k * Real.sin (k * x)) := funext hv
  refine ⟨by simp [u], by simp [u, hkL], by simp [u, hkL2], by simp [hv], by simp [hv, hkL], by simp [v], ?_, ?_⟩
  · intro x
    rw [hu']
    have h : HasDerivAt (fun x => k * Real.cos (k * x)) (k * (-Real.sin (k * x) * (k * 1))) x :=
      (((hasDerivAt_id x).const_mul k).cos).const_mul k
    rw [h.deriv]; simp only [u]; ring
  · intro x
    rw [hv']
    have h : HasDerivAt (fun x => -(k * Real.sin (k * x))) (-(k * (Real.cos (k * x) * (k * 1)))) x :=
      ((((hasDerivAt_id x).const_mul k).sin).const_mul k).neg
    rw [h.deriv]; simp only [v]; ring
