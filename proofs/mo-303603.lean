import OMAStatements.S_mo_303603
import Mathlib
open MeasureTheory
open scoped BoundedContinuousFunction
namespace Work
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
lemma prod_eq (f : X →ᵇ ℝ) :
    (∫ z : X × X, f z.1 - f z.2 ∂μ.prod ν) = (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  have hi : Integrable (fun z : X × X => f z.1 - f z.2) (μ.prod ν) := by
    apply (integrable_const (μ := μ.prod ν) (2 * ‖f‖)).mono'
    · exact ((f.continuous.measurable.comp measurable_fst).sub
        (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun z => (norm_sub_le _ _).trans (by
        linarith [f.norm_coe_le_norm z.1, f.norm_coe_le_norm z.2]))
  rw [integral_prod _ hi]
  simp_rw [integral_sub (integrable_const (μ := ν) _) (f.integrable (μ := ν))]
  simp [integral_sub (f.integrable (μ := μ)) (integrable_const (μ := μ) _)]
lemma bound (f : X →ᵇ ℝ) (hf : ‖f‖ ≤ 1) : |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2 := by
  have hb (ρ : Measure X) [IsProbabilityMeasure ρ] : |∫ x, f x ∂ρ| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := ρ) (Filter.Eventually.of_forall (fun x => (f.norm_coe_le_norm x).trans hf))
    simpa using h
  calc
    _ ≤ |∫ x, f x ∂μ| + |∫ x, f x ∂ν| := abs_sub _ _
    _ ≤ 2 := by linarith [hb μ, hb ν]
open OMA.S_mo_303603
lemma bdd : BddAbove {r | ∃ f : X →ᵇ ℝ, ‖f‖ ≤ 1 ∧ r = ∫ z : X × X, f z.1 - f z.2 ∂μ.prod ν} := by
  refine ⟨2, ?_⟩
  rintro r ⟨f,hf,rfl⟩
  rw [prod_eq]
  exact (le_abs_self _).trans (bound μ ν f hf)
lemma le_dist (f : X →ᵇ ℝ) (hf : ‖f‖ ≤ 1) : (∫ x, f x ∂μ) - ∫ x, f x ∂ν ≤ productDistance μ ν := by
  apply le_csSup (bdd μ ν)
  exact ⟨f,hf,(prod_eq μ ν f).symm⟩
lemma dist_le {a : ℝ} (h : ∀ f : X →ᵇ ℝ, ‖f‖ ≤ 1 → (∫ x, f x ∂μ) - ∫ x, f x ∂ν ≤ a) : productDistance μ ν ≤ a := by
  apply csSup_le
  · exact ⟨0, 0, by simp, by simp⟩
  · rintro r ⟨f,hf,rfl⟩; rw [prod_eq]; exact h f hf
end Work
open Work OMA.S_mo_303603
theorem OMA.solution : type_of% @OMA.S_mo_303603.main := by
  intro X _ _ _ _ μ ν σ _ _ _
  have hn (ρ τ : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] : 0 ≤ productDistance ρ τ := by
    simpa using le_dist ρ τ 0 (by simp)
  have hs (ρ τ : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] : productDistance ρ τ ≤ productDistance τ ρ := by
    apply dist_le
    intro f hf
    have h := le_dist τ ρ (-f) (by simpa using hf)
    simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at h
    linarith
  refine ⟨⟨hn μ ν, dist_le μ ν (fun f hf => (le_abs_self _).trans (bound μ ν f hf))⟩, ?_, le_antisymm (hs μ ν) (hs ν μ), ?_⟩
  · constructor
    · intro hz
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro f
      have hu (g : X →ᵇ ℝ) (hg : ‖g‖ ≤ 1) : (∫ x, g x ∂μ) = ∫ x, g x ∂ν := by
        have h1 := le_dist μ ν g hg
        have h2 := le_dist μ ν (-g) (by simpa using hg)
        rw [hz] at h1 h2
        simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at h2
        linarith
      let c : ℝ := ‖f‖ + 1
      have hc : 0 < c := by dsimp [c]; positivity
      have hg : ‖c⁻¹ • f‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
        apply (inv_mul_le_iff₀ hc).2
        dsimp [c]
        linarith
      have he := hu (c⁻¹ • f) hg
      simp only [BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul,
        integral_const_mul] at he
      exact mul_left_cancel₀ (ne_of_gt (inv_pos.mpr hc)) he
    · rintro rfl
      apply le_antisymm _ (hn μ μ)
      apply dist_le
      intro f hf
      simp
  · apply dist_le
    intro f hf
    linarith [le_dist μ ν f hf, le_dist ν σ f hf]
