import OMAStatements.S_mo_421011
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421011.main) := by
  intro h
  obtain ⟨x₀, hx⟩ := h (fun k => Real.exp (-k^2)) (fun x => Real.sqrt Real.pi * Real.exp (-x^2/4))
    (fun k => Real.exp_pos _) (by simpa using integrable_exp_neg_mul_sq (b := 1) one_pos)
    (by
      intro x
      have := integral_cexp_quadratic (b := (-1:ℂ)) (by norm_num : (-1:ℂ).re < 0) (Complex.I * x) 0
      simp only [add_zero] at this
      have e : ∀ k : ℝ, ((Real.exp (-k^2) : ℝ) : ℂ) * Complex.exp (Complex.I * (k:ℂ) * (x:ℂ))
          = Complex.exp (-1 * (k:ℂ)^2 + Complex.I * x * k) := by
        intro k
        rw [Complex.ofReal_exp]
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      simp only [e]
      rw [this]
      have : ((Real.sqrt Real.pi * Real.exp (-x^2/4) : ℝ) : ℂ)
          = (Real.pi : ℂ)^((1:ℂ)/2) * Complex.exp (-(x:ℂ)^2/4) := by
        push_cast
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
        push_cast; rfl
      rw [this]
      rw [neg_neg, div_one]
      congr 2
      rw [mul_pow, Complex.I_sq]; ring)
  have h1 := hx (|x₀| + 1)
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h2 : Real.exp (-(|x₀|+1)^2/4) < Real.exp (-x₀^2/4) := by
    apply Real.exp_lt_exp.2
    have : x₀^2 = |x₀|^2 := (sq_abs x₀).symm
    nlinarith [abs_nonneg x₀]
  nlinarith [mul_lt_mul_of_pos_left h2 hp]
