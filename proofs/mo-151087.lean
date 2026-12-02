import OMAStatements.S_mo_151087
import Mathlib

namespace OMAW151087
open MeasureTheory Set Real
open OMA.S_mo_151087

lemma nsq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  first
  | (rw [Complex.sq_norm, Complex.normSq_apply]; ring)
  | (rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)
  | (rw [Complex.sq_abs, Complex.normSq_apply]; ring)

/-- area of the planar region, in polar coordinates -/
lemma areaD (a b : ℝ) (hab : ∀ x y : ℝ, (a * x + b * y) ^ 2 ≤ x ^ 2 + y ^ 2) :
    volume {w : ℂ | ‖w‖ ^ 3 - ‖w‖ ≤ (a * w.re + b * w.im) / 2} = ENNReal.ofReal π := by
  set T := {w : ℂ | ‖w‖ ^ 3 - ‖w‖ ≤ (a * w.re + b * w.im) / 2} with hTdef
  have hTc : IsClosed T := isClosed_le (by fun_prop) (by fun_prop)
  set g : ℝ → ℝ := fun θ => (a * cos θ + b * sin θ) / 2 with hg
  have hgb : ∀ θ, |g θ| ≤ 1 / 2 := by
    intro θ
    have h1 := hab (cos θ) (sin θ)
    rw [cos_sq_add_sin_sq] at h1
    have : |a * cos θ + b * sin θ| ≤ 1 := by
      rw [← abs_one]; exact sq_le_sq.1 (by simpa using h1)
    simp only [hg, abs_div]; rw [abs_two]; linarith
  set s : ℝ → ℝ := fun θ => √(1 + g θ) with hs
  have hs2 : ∀ θ, s θ ^ 2 = 1 + g θ := fun θ => by
    simp only [hs]; rw [sq_sqrt]; linarith [(abs_le.1 (hgb θ)).1]
  have hs0 : ∀ θ, 0 ≤ s θ := fun θ => sqrt_nonneg _
  have hscont : Continuous s := by simp only [hs, hg]; fun_prop
  set R : Set (ℝ × ℝ) := {p | 0 < p.1} ∩ {p | p.1 ≤ s p.2} ∩ {p | -π < p.2} ∩ {p | p.2 < π}
    with hR
  have hRm : MeasurableSet R := by
    refine (((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (hscont.measurable.comp measurable_snd))).inter
      (measurableSet_lt measurable_const measurable_snd)).inter
      (measurableSet_lt measurable_snd measurable_const)
  clear_value R s g
  -- polar form of membership
  have hmem : ∀ p : ℝ × ℝ, 0 < p.1 → (Complex.polarCoord.symm p ∈ T ↔ p.1 ≤ s p.2) := by
    intro p hp
    have hw : Complex.polarCoord.symm p = ⟨p.1 * cos p.2, p.1 * sin p.2⟩ := by
      apply Complex.ext <;> simp [Complex.polarCoord_symm_apply, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      have h2 := nsq (Complex.polarCoord.symm p)
      rw [hw] at h2 ⊢
      simp only at h2
      have : ‖(⟨p.1 * cos p.2, p.1 * sin p.2⟩ : ℂ)‖ ^ 2 = p.1 ^ 2 := by
        rw [h2]; nlinarith [cos_sq_add_sin_sq p.2]
      rw [← sqrt_sq (norm_nonneg _), this, sqrt_sq hp.le]
    simp only [hTdef, mem_setOf_eq]
    rw [hn, hw]
    simp only
    have e2 := hs2 p.2
    have e0 := hs0 p.2
    simp only [hg] at e2
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have : p.1 ^ 2 ≤ 1 + (a * cos p.2 + b * sin p.2) / 2 := by
        have h' : p.1 * (p.1 ^ 2 - 1 - (a * cos p.2 + b * sin p.2) / 2) ≤ 0 := by nlinarith
        by_contra h3; push_neg at h3; nlinarith
      nlinarith
    · intro h
      have : p.1 ^ 2 ≤ 1 + (a * cos p.2 + b * sin p.2) / 2 := by nlinarith
      nlinarith
  clear_value T
  have hpt : ∀ p : ℝ × ℝ,
      polarCoord.target.indicator
        (fun p => ENNReal.ofReal p.1 • T.indicator 1 (Complex.polarCoord.symm p)) p
        = R.indicator (fun p => ENNReal.ofReal p.1) p := by
    intro p
    rw [polarCoord_target]
    simp only [Set.indicator_apply, hR, mem_inter_iff, mem_setOf_eq, mem_prod, mem_Ioi,
      mem_Ioo]
    by_cases h1 : 0 < p.1
    · have hiff := hmem p h1
      split_ifs <;> first | (simp; done) | (exfalso; tauto) | (exfalso; simp_all; done) | simp_all
    · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1.1.1)]
  have step1 : volume T = ∫⁻ p : ℝ × ℝ, R.indicator (fun p => ENNReal.ofReal p.1) p := by
    rw [← lintegral_indicator_one hTc.measurableSet,
      ← Complex.lintegral_comp_polarCoord_symm,
      ← lintegral_indicator polarCoord.open_target.measurableSet]
    congr 1; funext p; exact hpt p
  have hmeasG : Measurable (R.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1)) :=
    measurable_fst.ennreal_ofReal.indicator hRm
  have inner : ∀ θ, ∫⁻ r, R.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (r, θ)
      = (Ioo (-π) π).indicator (fun θ => ENNReal.ofReal ((1 + g θ) / 2)) θ := by
    intro θ
    by_cases hθ : θ ∈ Ioo (-π) π
    · rw [indicator_of_mem hθ]
      have : (fun r => R.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (r, θ))
          = (Ioc 0 (s θ)).indicator (fun r => ENNReal.ofReal r) := by
        funext r
        simp only [Set.indicator_apply, hR, mem_inter_iff, mem_setOf_eq, mem_Ioc]
        have := hθ.1; have := hθ.2
        split_ifs <;> first | rfl | (exfalso; tauto) | (exfalso; simp_all; done) | simp_all
      rw [this, lintegral_indicator measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal]
      · rw [integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (hs0 θ), integral_id, ← hs2 θ]
        congr 1; ring
      · exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => hr.1.le)
    · rw [Set.indicator_apply, if_neg hθ]
      have : (fun r => R.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (r, θ))
          = fun _ => 0 := by
        funext r
        simp only [Set.indicator_apply, hR, mem_inter_iff, mem_setOf_eq]
        simp only [mem_Ioo, not_and_or, not_lt] at hθ
        rcases hθ with h | h
        · have : ¬ (-π < θ) := by linarith
          simp [this]
        · have : ¬ (θ < π) := by linarith
          simp [this]
      rw [this, lintegral_zero]
  rw [step1, Measure.volume_eq_prod, lintegral_prod_symm _ hmeasG.aemeasurable]
  simp_rw [inner]
  rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have : (fun θ => (1 + g θ) / 2) = fun θ => (1 / 2 : ℝ) + ((a / 4) * cos θ + (b / 4) * sin θ) := by
      funext θ; simp only [hg]; ring
    rw [this, intervalIntegral.integral_add (by simp) (by
        apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin]
    simp; ring
  · exact (Continuous.integrableOn_Icc (by simp only [hg]; fun_prop)).mono_set Ioo_subset_Icc_self
  · exact ae_of_all _ fun θ => by
      have := (abs_le.1 (hgb θ)).1
      show (0:ℝ) ≤ (1 + g θ) / 2
      linarith

open scoped RealInnerProductSpace

lemma main' : ∃ S : Set E3, IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
      (∃ p : E3, IsEquiarealPoint S p) ∧ ∀ (c : E3) (r : ℝ), S ≠ Metric.closedBall c r := by
  set bE := EuclideanSpace.basisFun (Fin 3) ℝ
  set e : E3 := bE 0
  set f : E3 := bE 1
  have he1 : ‖e‖ = 1 := bE.orthonormal.1 0
  have hf1 : ‖f‖ = 1 := bE.orthonormal.1 1
  have hef : (inner ℝ (e) (f)) = 0 := bE.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
  have hie : ∀ z : E3, |(inner ℝ (e) (z))| ≤ ‖z‖ := fun z => by
    have := abs_real_inner_le_norm e z; rwa [he1, one_mul] at this
  clear_value e f
  refine ⟨{z : E3 | ‖z‖ ^ 3 - ‖z‖ ≤ (inner ℝ (e) (z)) / 2}, ?_, ?_, ?_, ?_, ?_⟩
  · have hcl : IsClosed {z : E3 | ‖z‖ ^ 3 - ‖z‖ ≤ (inner ℝ (e) (z)) / 2} :=
      isClosed_le ((continuous_norm.pow 3).sub continuous_norm)
        ((continuous_const.inner continuous_id).div_const 2)
    refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset hcl ?_
    intro z hz
    simp only [mem_setOf_eq] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := (abs_le.1 (hie z)).2
    have h0 := norm_nonneg z
    by_contra h
    push_neg at h
    nlinarith [mul_pos (by linarith : (0:ℝ) < ‖z‖) (by nlinarith : (0:ℝ) < ‖z‖ ^ 2 - 3 / 2)]
  · intro x hx y hy t u ht hu htu
    simp only [mem_setOf_eq] at hx hy ⊢
    have hinner : (inner ℝ (e) (t • x + u • y)) = t * (inner ℝ (e) (x)) + u * (inner ℝ (e) (y)) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hC : ‖t • x + u • y‖ ≤ t * ‖x‖ + u * ‖y‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg hu]
    have hiz := abs_le.1 (hie (t • x + u • y))
    rw [hinner] at hiz ⊢
    set C := ‖t • x + u • y‖
    set A := ‖x‖
    set B := ‖y‖
    have hA : 0 ≤ A := norm_nonneg _
    have hB : 0 ≤ B := norm_nonneg _
    have hC0 : 0 ≤ C := norm_nonneg _
    by_cases hc : C ^ 2 ≤ 1 / 2
    · nlinarith [mul_nonneg hC0 (by linarith : (0:ℝ) ≤ 1 / 2 - C ^ 2)]
    · push_neg at hc
      set M := t * A + u * B
      have hMC : C ≤ M := hC
      have k0 : 0 ≤ M ^ 2 + M * C + C ^ 2 - 1 := by nlinarith
      have k1 : C ^ 3 - C ≤ M ^ 3 - M := by
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M - C) k0]
      have hu' : u = 1 - t := by linarith
      have k2 : M ^ 3 ≤ t * A ^ 3 + u * B ^ 3 := by
        have hid : t * A ^ 3 + u * B ^ 3 - M ^ 3 = t * u * (A - B) ^ 2 * (A + B + M) := by
          simp only [M]; rw [hu']; ring
        have : 0 ≤ t * u * (A - B) ^ 2 * (A + B + M) := by
          apply mul_nonneg (mul_nonneg (mul_nonneg ht hu) (sq_nonneg _))
          have : 0 ≤ M := by positivity
          linarith
        linarith
      have k3 := mul_le_mul_of_nonneg_left hx ht
      have k4 := mul_le_mul_of_nonneg_left hy hu
      nlinarith
  · refine ⟨0, mem_interior.2 ⟨Metric.ball 0 (1 / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    simp only [mem_setOf_eq]
    have h1 := (abs_le.1 (hie z)).1
    have h0 := norm_nonneg z
    nlinarith [mul_nonneg h0 (by nlinarith : (0:ℝ) ≤ 1 / 2 - ‖z‖ ^ 2)]
  · refine ⟨0, by simp, ENNReal.ofReal π, ?_⟩
    intro P h0 hd
    set V := P.direction
    have hPV : ∀ x, x ∈ P ↔ x ∈ V := fun x => by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem h0 x, vsub_eq_sub, sub_zero]
    let eB : OrthonormalBasis (Fin 2) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hd)
    let J : ℂ ≃ₗᵢ[ℝ] V := Complex.orthonormalBasisOneI.repr.trans eB.repr.symm
    let L : ℂ →ₗᵢ[ℝ] E3 := V.subtypeₗᵢ.comp J.toLinearIsometry
    have hL : ∀ w, L w = ((J w : V) : E3) := fun w => rfl
    have hsec : {z : E3 | ‖z‖ ^ 3 - ‖z‖ ≤ (inner ℝ (e) (z)) / 2} ∩ (P : Set E3)
        = L '' (L ⁻¹' {z : E3 | ‖z‖ ^ 3 - ‖z‖ ≤ (inner ℝ (e) (z)) / 2}) := by
      ext x; constructor
      · rintro ⟨hxS, hxP⟩
        have hx' : L (J.symm ⟨x, (hPV x).1 hxP⟩) = x := by
          rw [hL, J.apply_symm_apply]
        refine ⟨J.symm ⟨x, (hPV x).1 hxP⟩, ?_, hx'⟩
        rw [mem_preimage, hx']; exact hxS
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw, (hPV _).2 (by rw [hL]; exact (J w).2)⟩
    set a := (inner ℝ (e) (L 1))
    set b := (inner ℝ (e) (L Complex.I))
    have hlin : ∀ w : ℂ, (inner ℝ (e) (L w)) = a * w.re + b * w.im := by
      intro w
      have hw : L w = w.re • L 1 + w.im • L Complex.I := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        apply Complex.ext <;> simp
      rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hpre : L ⁻¹' {z : E3 | ‖z‖ ^ 3 - ‖z‖ ≤ (inner ℝ (e) (z)) / 2}
        = {w : ℂ | ‖w‖ ^ 3 - ‖w‖ ≤ (a * w.re + b * w.im) / 2} := by
      ext w
      simp only [mem_preimage, mem_setOf_eq, L.norm_map, hlin]
    have hab : ∀ x y : ℝ, (a * x + b * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
      intro x y
      have h1 := hie (L ⟨x, y⟩)
      rw [hlin, L.norm_map] at h1
      have h2 := nsq ⟨x, y⟩
      simp only at h1 h2
      have h3 := abs_le.1 h1
      have h4 := norm_nonneg (⟨x, y⟩ : ℂ)
      nlinarith
    have hiso : μHE[2] (L '' (L ⁻¹' {z : E3 | ‖z‖ ^ 3 - ‖z‖ ≤ (inner ℝ (e) (z)) / 2}))
        = μHE[2] (L ⁻¹' {z : E3 | ‖z‖ ^ 3 - ‖z‖ ≤ (inner ℝ (e) (z)) / 2}) := by
      have := L.isometry
      exact?
    have hvol : (μHE[2] : Measure ℂ) = volume := by
      have : (μHE[Module.finrank ℝ ℂ] : Measure ℂ) = volume := by exact?
      rwa [Complex.finrank_real_complex] at this
    rw [hsec, hiso, hvol, hpre, areaD a b hab]
  · intro c r hS
    have mem : ∀ z, z ∈ Metric.closedBall c r ↔ ‖z‖ ^ 3 - ‖z‖ ≤ (inner ℝ (e) (z)) / 2 :=
      fun z => (Set.ext_iff.1 hS z).symm
    have hee : (inner ℝ (e) (e)) = 1 := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
    have d1 : ‖f - c‖ ≤ r := by
      rw [← dist_eq_norm, ← Metric.mem_closedBall, mem, hf1, hef]; norm_num
    have d2 : ‖-f - c‖ ≤ r := by
      rw [← dist_eq_norm, ← Metric.mem_closedBall, mem, norm_neg, hf1, inner_neg_right, hef]
      norm_num
    have d3 : r < ‖(-18/25 : ℝ) • e - c‖ := by
      rw [← dist_eq_norm, ← not_le, ← Metric.mem_closedBall, mem, norm_smul, he1,
        real_inner_smul_right, hee, Real.norm_eq_abs]
      norm_num
    have d4 : r < ‖(123/100 : ℝ) • e - c‖ := by
      rw [← dist_eq_norm, ← not_le, ← Metric.mem_closedBall, mem, norm_smul, he1,
        real_inner_smul_right, hee, Real.norm_eq_abs]
      norm_num
    have r0 : 0 ≤ r := (norm_nonneg _).trans d1
    have s1 : ‖f - c‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (f - c)]
    have s2 : ‖-f - c‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (-f - c)]
    have s3 : r ^ 2 < ‖(-18/25 : ℝ) • e - c‖ ^ 2 := by nlinarith
    have s4 : r ^ 2 < ‖(123/100 : ℝ) • e - c‖ ^ 2 := by nlinarith
    rw [norm_sub_sq_real, hf1] at s1
    rw [norm_sub_sq_real, norm_neg, hf1, inner_neg_left] at s2
    rw [norm_sub_sq_real, norm_smul, he1, real_inner_smul_left, Real.norm_eq_abs] at s3 s4
    norm_num at s3 s4
    nlinarith

end OMAW151087

theorem OMA.solution : type_of% @OMA.S_mo_151087.main := OMAW151087.main'
