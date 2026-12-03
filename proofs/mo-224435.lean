import OMAStatements.S_mo_224435
import Mathlib

namespace Disp
open MeasureTheory Filter Topology OMA.S_mo_224435

noncomputable def T0 : W0 →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ (0:ℝ)).comp
    ((ContinuousLinearMap.snd ℝ Bounded Bounded).comp W0.subtypeL)

lemma T0_apply (φ : Tests) : T0 (testInW0 φ) = deriv φ 0 := by
  simp [T0, testInW0, jet]
  first
    | (unfold lineDeriv; simp; done)
    | (unfold lineDeriv; simp only [zero_add, smul_eq_mul, mul_one]; done)
    | (unfold lineDeriv; simp only [zero_add, smul_eq_mul, mul_one]; rfl)
    | (rw [lineDeriv]; simp)

noncomputable def b : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def η (y : ℝ) : ℝ := y * b y

lemma η_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η := contDiff_id.mul b.contDiff

lemma η_cs : HasCompactSupport η := b.hasCompactSupport.mul_left

lemma η_hasDeriv (y : ℝ) : HasDerivAt η (deriv η y) y :=
  ((η_smooth.differentiable (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)) y).hasDerivAt

lemma η_deriv0 : deriv η 0 = 1 := by
  have h1 : HasDerivAt η (1 * b 0 + 0 * deriv b 0) 0 :=
    (hasDerivAt_id (0:ℝ)).mul (((b.contDiff (n := ⊤)).differentiable (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)) 0).hasDerivAt
  rw [h1.deriv]
  have : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  simp [this]

lemma η_deriv_zero (y : ℝ) (hy : 2 < |y|) : deriv η y = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have h1 := tsupport_deriv_subset (𝕜 := ℝ) (f := η) h
  have h2 := tsupport_mul_subset_right (f := fun y : ℝ => y) (g := (b : ℝ → ℝ)) h1
  rw [b.tsupport_eq] at h2
  simp [b, Metric.mem_closedBall] at h2
  linarith

noncomputable def φn (n : ℕ) : Tests :=
  ⟨fun x => ((n:ℝ)+1)⁻¹ * η (((n:ℝ)+1) * x),
   contDiff_const.mul (η_smooth.comp (contDiff_const.mul contDiff_id)),
   (η_cs.comp_smul (by positivity : ((n:ℝ)+1) ≠ 0)).mul_left,
   by simp⟩

lemma φn_coe (n : ℕ) : (⇑(φn n)) = fun x => ((n:ℝ)+1)⁻¹ * η (((n:ℝ)+1) * x) := rfl

lemma φn_deriv (n : ℕ) (x : ℝ) : deriv (φn n) x = deriv η (((n:ℝ)+1) * x) := by
  rw [φn_coe]
  have hc : ((n:ℝ)+1) ≠ 0 := by positivity
  have h := ((η_hasDeriv (((n:ℝ)+1) * x)).comp x ((hasDerivAt_id x).const_mul ((n:ℝ)+1))).const_mul ((n:ℝ)+1)⁻¹
  have h2 : deriv (fun x => ((n:ℝ)+1)⁻¹ * η (((n:ℝ)+1) * x)) x = _ := h.deriv
  rw [h2]
  field_simp

end Disp

open Disp MeasureTheory Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224435.main) := by
  intro H
  obtain ⟨f, g, hf, hg, hT⟩ := H T0
  obtain ⟨C, hC⟩ := η_smooth.continuous.bounded_above_of_compact_support η_cs
  obtain ⟨D, hD⟩ := (η_smooth.continuous_deriv (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).bounded_above_of_compact_support η_cs.deriv
  have key : ∀ n : ℕ, (1:ℝ) = (∫ x, f x * φn n x) - ∫ x, g x * deriv (φn n) x := by
    intro n
    rw [← hT, T0_apply, φn_deriv]; simp [η_deriv0]
  have L1 : Tendsto (fun n : ℕ => ∫ x, f x * φn n x) atTop (𝓝 (∫ x : ℝ, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => C * ‖f x‖)
    · intro n
      exact hf.aestronglyMeasurable.mul (φn n).continuous.aestronglyMeasurable
    · exact hf.norm.const_mul C
    · intro n
      refine Eventually.of_forall (fun x => ?_)
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      have hc0 : (0:ℝ) < (n:ℝ)+1 := by positivity
      have hc1 : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by have := n.cast_nonneg (α := ℝ); linarith)
      show ‖f x * (((n:ℝ)+1)⁻¹ * η (((n:ℝ)+1) * x))‖ ≤ C * ‖f x‖
      rw [norm_mul, norm_mul, mul_comm, Real.norm_of_nonneg (inv_nonneg.2 hc0.le)]
      have := hC (((n:ℝ)+1) * x)
      have h3 : ((n:ℝ)+1)⁻¹ * ‖η (((n:ℝ)+1) * x)‖ ≤ C := by
        nlinarith [norm_nonneg (η (((n:ℝ)+1) * x)), inv_nonneg.2 hc0.le]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    · refine Eventually.of_forall (fun x => ?_)
      apply squeeze_zero_norm (a := fun n : ℕ => ‖f x‖ * C * (1 / ((n:ℝ)+1)))
      · intro n
        have hc0 : (0:ℝ) < (n:ℝ)+1 := by positivity
        show ‖f x * (((n:ℝ)+1)⁻¹ * η (((n:ℝ)+1) * x))‖ ≤ _
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hc0.le), one_div]
        have := hC (((n:ℝ)+1) * x)
        have h4 : 0 ≤ ‖f x‖ := norm_nonneg _
        nlinarith [inv_nonneg.2 hc0.le, mul_nonneg (mul_nonneg h4 (inv_nonneg.2 hc0.le)) (sub_nonneg.2 this)]
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (‖f x‖ * C)
  have L2 : Tendsto (fun n : ℕ => ∫ x, g x * deriv (φn n) x) atTop (𝓝 (∫ x : ℝ, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => D * ‖g x‖)
    · intro n
      have : Continuous (deriv (φn n)) := by
        rw [funext (φn_deriv n)]
        exact (η_smooth.continuous_deriv (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).comp (continuous_const.mul continuous_id)
      exact hg.aestronglyMeasurable.mul this.aestronglyMeasurable
    · exact hg.norm.const_mul D
    · intro n
      refine Eventually.of_forall (fun x => ?_)
      rw [φn_deriv, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)
    · have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae] with x hx
      apply tendsto_const_nhds.congr'
      have hx' : 0 < |x| := abs_pos.2 hx
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / |x|)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [φn_deriv, η_deriv_zero, mul_zero]
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)+1)]
      have : (2/|x|) < (n:ℝ)+1 := by
        have : (N:ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_lt_iff₀ hx'] at this; linarith
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) ((L1.sub L2).congr (fun n => (key n).symm))
  simp at this
