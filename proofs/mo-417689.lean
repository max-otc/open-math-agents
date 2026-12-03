import OMAStatements.S_mo_417689
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417689.main) := by
  rintro ⟨C, hC, h⟩
  set l := Real.log (4 * C) with hl
  set T := 1 + |l| with hT
  set ε := Real.exp (-4 * T) / 4 with hε
  have hεpos : 0 < ε := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hεle : ε ≤ 1/4 := by
    have : Real.exp (-4 * T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hε]; linarith
  obtain ⟨s, hs1, hs2⟩ := h 2 ![1 - ε, ε] ![3/4, 1/4]
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> try norm_num)
    (by simp [Fin.sum_univ_two])
    (by simp [Fin.sum_univ_two]; try norm_num)
  have key : ∀ f : Fin 2 → ℝ, ∑ i ∈ s, f i
      = (if (0:Fin 2) ∈ s then f 0 else 0) + (if (1:Fin 2) ∈ s then f 1 else 0) := by
    intro f
    have : ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [this, Fin.sum_univ_two]
  rw [key] at hs1 hs2
  have hx : 1 - ε ≤ (if (0:Fin 2) ∈ s then (![1 - ε, ε] : Fin 2 → ℝ) 0 else 0)
      + (if (1:Fin 2) ∈ s then (![1 - ε, ε] : Fin 2 → ℝ) 1 else 0) := by
    by_cases h0 : (0:Fin 2) ∈ s
    · by_cases h1 : (1:Fin 2) ∈ s
      · simp [h0, h1] <;> try linarith
      · simp [h0, h1]
    · exfalso
      by_cases h1 : (1:Fin 2) ∈ s
      · simp [h0, h1] at hs1 <;> try norm_num at hs1
      · simp [h0, h1] at hs1 <;> try norm_num at hs1
  have hKL : T - 1/4 ≤ ∑ i, (![3/4, 1/4] : Fin 2 → ℝ) i
      * Real.log ((![3/4, 1/4] : Fin 2 → ℝ) i / (![1 - ε, ε] : Fin 2 → ℝ) i) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have h1 : Real.log ((1/4) / ε) = 4 * T := by
      have : (1/4 : ℝ) / ε = Real.exp (4 * T) := by
        rw [hε]
        have := Real.exp_pos (-4 * T)
        field_simp
        rw [← Real.exp_add]; ring_nf <;> simp
      rw [this, Real.log_exp]
    have h2 : -(1/3 : ℝ) ≤ Real.log ((3/4) / (1 - ε)) := by
      have hp : 0 < (3/4 : ℝ) / (1 - ε) := by apply div_pos <;> linarith
      have := Real.one_sub_inv_le_log_of_pos hp
      have : ((3/4 : ℝ) / (1 - ε))⁻¹ ≤ 4/3 := by
        rw [inv_div, div_le_iff₀ (by norm_num)]; linarith
      linarith
    rw [h1]; linarith
  have hexp : Real.exp (-(∑ i, (![3/4, 1/4] : Fin 2 → ℝ) i
      * Real.log ((![3/4, 1/4] : Fin 2 → ℝ) i / (![1 - ε, ε] : Fin 2 → ℝ) i))) ≤ (4 * C)⁻¹ := by
    calc _ ≤ Real.exp (-l) := by
          apply Real.exp_le_exp.mpr
          have := le_abs_self l
          linarith
      _ = (4 * C)⁻¹ := by rw [Real.exp_neg, hl, Real.exp_log (by positivity)]
  have : C * (4 * C)⁻¹ = 1/4 := by field_simp <;> try ring
  have := mul_le_mul_of_nonneg_left hexp hC.le
  linarith
