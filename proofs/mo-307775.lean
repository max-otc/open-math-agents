import OMAStatements.S_mo_307775
import Mathlib
open OMA.S_mo_307775
namespace CircleProof
noncomputable def x (a t : ℝ) := (1 + Real.cos (a*t))/2
noncomputable def y (a t : ℝ) := (1 + Real.sin (a*t))/2
lemma dx (a : ℝ) : deriv (x a) = fun t => -Real.sin (a*t)*a/2 := by
  funext t
  change deriv (fun s : ℝ => (1 + Real.cos (a*s))/2) t = _
  simpa only [id_eq, mul_one] using (((((hasDerivAt_id t).const_mul a).cos).const_add 1).div_const 2).deriv
lemma dy (a : ℝ) : deriv (y a) = fun t => Real.cos (a*t)*a/2 := by
  funext t
  change deriv (fun s : ℝ => (1 + Real.sin (a*s))/2) t = _
  simpa only [id_eq, mul_one] using (((((hasDerivAt_id t).const_mul a).sin).const_add 1).div_const 2).deriv
lemma ddx (a t : ℝ) : deriv (deriv (x a)) t = -Real.cos (a*t)*a^2/2 := by
  rw [dx]
  convert (((((hasDerivAt_id t).const_mul a).sin).neg.mul_const a).div_const 2).deriv using 1 <;> simp only [id_eq, Pi.neg_apply, mul_one] <;> ring
lemma ddy (a t : ℝ) : deriv (deriv (y a)) t = -Real.sin (a*t)*a^2/2 := by
  rw [dy]
  convert (((((hasDerivAt_id t).const_mul a).cos).mul_const a).div_const 2).deriv using 1 <;> simp only [id_eq, Pi.neg_apply, mul_one] <;> ring
lemma sp (a t : ℝ) (ha : 0 < a) : speed (x a) (y a) t = a/2 := by
  unfold speed
  rw [dx, dy]
  have h := Real.sin_sq_add_cos_sq (a*t)
  have he : (-Real.sin (a*t)*a/2)^2 + (Real.cos (a*t)*a/2)^2 = (a/2)^2 := by linear_combination (a^2/4)*h
  rw [he, Real.sqrt_sq (by positivity)]
lemma curv (a t : ℝ) (ha : 0 < a) : curvature (x a) (y a) t = 2 := by
  unfold curvature
  rw [ddx, ddy, dx, dy, sp a t ha]
  have h := Real.sin_sq_add_cos_sq (a*t)
  have he : -Real.sin (a*t)*a/2 * (-Real.sin (a*t)*a^2/2) - Real.cos (a*t)*a/2 * (-Real.cos (a*t)*a^2/2) = a^3/4 := by
    linear_combination (a^3/4)*h
  rw [he, abs_of_pos (by positivity)]
  field_simp
  <;> ring
end CircleProof
 theorem OMA.solution : type_of% @OMA.S_mo_307775.main := by
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt (max (M / Real.pi) 0)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hpi := Real.pi_pos
  have ha : 0 < 2 * Real.pi * (n : ℝ) := by positivity
  let a : ℝ := 2 * Real.pi * n
  refine ⟨CircleProof.x a, CircleProof.y a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; unfold CircleProof.x; fun_prop
  · intro k; unfold CircleProof.y; fun_prop
  · intro t
    unfold CircleProof.x
    have hp := Real.cos_periodic.nat_mul n (a*t)
    dsimp [a] at *
    convert congrArg (fun z : ℝ => (1+z)/2) hp using 1 <;> congr 2 <;> ring
  · intro t
    unfold CircleProof.y
    have hp := Real.sin_periodic.nat_mul n (a*t)
    dsimp [a] at *
    convert congrArg (fun z : ℝ => (1+z)/2) hp using 1 <;> congr 2 <;> ring
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · unfold CircleProof.x; constructor <;> nlinarith [Real.neg_one_le_cos (a*t), Real.cos_le_one (a*t)]
    · unfold CircleProof.y; constructor <;> nlinarith [Real.neg_one_le_sin (a*t), Real.sin_le_one (a*t)]
    · rw [CircleProof.sp a t ha]
      have hh : M / Real.pi < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      have := (div_lt_iff₀ hpi).mp hh
      dsimp [a]; nlinarith
  · intro t; exact CircleProof.curv a t ha
