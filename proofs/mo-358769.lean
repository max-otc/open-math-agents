import OMAStatements.S_mo_358769
import Mathlib
open Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358769.main) := by
  intro H
  have key := H (1/2) (fun w => exp (w/2)) (by
      apply Differentiable.differentiableOn
      fun_prop) (by
      intro w _
      show exp ((w + 2 * (Real.pi:ℂ) * I)/2) = exp (1/2 * (2 * (Real.pi:ℂ) * I)) * exp (w/2)
      rw [← Complex.exp_add]; congr 1; ring)
  obtain ⟨f, m, r, -, hr, hr1, hall⟩ := key.1 ⟨fun _ => 1, 1, analyticAt_const.meromorphicAt, one_pos, le_refl _, by
      intro w _; rw [mul_one]; congr 1; ring⟩
  set w0 : ℂ := ((Real.log (r/2) : ℝ) : ℂ) with hw0
  have hn : ‖exp w0‖ = r/2 := by
    rw [hw0, Complex.norm_exp_ofReal]
    exact Real.exp_log (by linarith)
  have hp : exp (w0 + 2 * (Real.pi:ℂ) * I) = exp w0 := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h1 := hall w0 (by rw [hn]; linarith)
  have h2 := hall (w0 + 2 * (Real.pi:ℂ) * I) (by rw [hp, hn]; linarith)
  rw [hp] at h2
  have h3 : exp (w0/2) = exp ((w0 + 2 * (Real.pi:ℂ) * I)/2) := by
    rw [h1, h2]
  have h4 : exp ((w0 + 2 * (Real.pi:ℂ) * I)/2) = - exp (w0/2) := by
    have : (w0 + 2 * (Real.pi:ℂ) * I)/2 = w0/2 + Real.pi * I := by ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [h4] at h3
  have : exp (w0/2) = 0 := by linear_combination (1/2) * h3
  exact Complex.exp_ne_zero _ this
