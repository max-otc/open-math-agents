import OMAStatements.S_mo_419300
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419300.main) := by
  intro h
  obtain ⟨C, hC, hmain⟩ := h 2 le_rfl 1 one_pos 1 (by norm_num)
  have key := hmain (fun r => Real.sqrt r - 1) (fun r => (2 * Real.sqrt r)⁻¹)
    (fun r => -(2 * (1 / (2 * Real.sqrt r))) / (2 * Real.sqrt r) ^ 2) (fun _ => 0)
    (by fun_prop) (by simp)
    (by
      intro r hr
      have : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr.1).ne'
      apply ContinuousAt.continuousWithinAt
      have hc : ContinuousAt Real.sqrt r := Real.continuous_sqrt.continuousAt
      have h2 : (2 * Real.sqrt r) ≠ 0 := mul_ne_zero two_ne_zero this
      exact ((continuousAt_const.mul (continuousAt_const.div (continuousAt_const.mul hc) h2)).neg).div
        ((continuousAt_const.mul hc).pow 2) (pow_ne_zero 2 h2))
    (by
      intro r hr
      have hr0 : r ≠ 0 := hr.1.ne'
      have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr.1
      refine ⟨?_, ?_, ?_⟩
      · simpa [one_div] using (Real.hasDerivAt_sqrt hr0).sub_const 1
      · have := ((Real.hasDerivAt_sqrt hr0).const_mul 2).inv (by positivity : (2 * Real.sqrt r) ≠ 0)
        exact this
      · have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.1.le
        set s := Real.sqrt r with hsdef
        have hs0 : s ≠ 0 := hs.ne'
        rw [show r = s ^ 2 from hsq.symm]
        push_cast
        field_simp
        ring)
    0 le_rfl (by simp) (1/2) ⟨by norm_num, by norm_num⟩
  have hp : 0 < (2 * Real.sqrt (1/2 : ℝ))⁻¹ := by positivity
  simp only [mul_zero] at key
  have := abs_pos.2 hp.ne'
  linarith
