import OMAStatements.S_mo_303813
import Mathlib

open MeasureTheory Filter
open scoped Topology
open OMA.S_mo_303813

namespace ResetProof
lemma invariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : ℝ → ℝ) (hF : Integrable F μ) (t : ℝ) :
    ∫ x, P μ t F x ∂μ = ∫ x, F x ∂μ := by
  unfold P
  have hc : Integrable (fun _ : ℝ => ∫ y, F y ∂μ) μ := integrable_const _
  have hs : Integrable (fun x => F x - ∫ y, F y ∂μ) μ := hF.sub hc
  rw [integral_add hc (hs.const_mul (Real.exp (-t)))]
  rw [integral_const_mul, integral_sub hF hc]
  simp
end ResetProof

theorem OMA.solution : type_of% @OMA.S_mo_303813.main := by
  intro μ inst
  refine ⟨ResetProof.invariant μ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF s t x
    simp only [P, show (∫ y, (∫ z, F z ∂μ) + Real.exp (-t) * (F y - ∫ z, F z ∂μ) ∂μ) = ∫ y, F y ∂μ from ResetProof.invariant μ F hF t]
    rw [show -(s + t) = -s + -t by ring, Real.exp_add]
    ring
  · intro F x
    simp [P]
  · intro t x
    simp [P]
  · intro F hF hpos t ht x
    have hm : 0 ≤ ∫ y, F y ∂μ := integral_nonneg hpos
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hp := Real.exp_pos (-t)
    unfold P
    nlinarith [mul_nonneg (sub_nonneg.mpr he) hm, mul_nonneg hp.le (hpos x)]
  · intro F x t
    have hd := (((hasDerivAt_id t).neg).exp).mul_const
      (F x - ∫ y, F y ∂μ)
    have hh := hd.const_add (∫ y, F y ∂μ)
    simpa [P, correction] using hh
  · intro F x
    have hh := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [correction] using hh.mul_const (F x - ∫ y, F y ∂μ)
  · intro F t x
    simp [P, correction]
