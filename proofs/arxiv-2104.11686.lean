import OMAStatements.S_arxiv_2104_11686
import Mathlib
open MeasureTheory Set
namespace Buckling
lemma power_integral (p a z : ℝ) (hp : 0 < p) :
    (∫ t in a..z, (z-t)^(p-1)) = ((z-a)^p) / p := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (p-1)) z]
  rw [integral_rpow]
  · simp [Real.zero_rpow (ne_of_gt hp)]
  · left
    linarith

lemma term (p a z : ℝ) (hp : 0 < p) (ha : 0 ≤ a) (haz : a < z) :
    IntervalIntegrable (fun t => if a < t then (z-t)^(p-1) else 0) volume 0 z ∧
    (∫ t in (0:ℝ)..z, if a < t then (z-t)^(p-1) else 0) = (z-a)^p / p := by
  have hz : 0 ≤ z := le_trans ha haz.le
  have hint : IntervalIntegrable (fun t : ℝ => (z-t)^(p-1)) volume a z := by
    by_contra h
    have hzero := intervalIntegral.integral_undef h
    rw [power_integral p a z hp] at hzero
    exact (ne_of_gt (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr haz) p) hp)) hzero
  have hs : Ioi a ∩ Ioc 0 z = Ioc a z := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · tauto
    · intro h
      exact ⟨h.1, lt_of_le_of_lt ha h.1, h.2⟩
  have hind : (fun t : ℝ => if a < t then (z-t)^(p-1) else 0) =
      (Ioi a).indicator (fun t => (z-t)^(p-1)) := by
    ext t
    simp [Set.indicator]
  constructor
  · rw [hind, intervalIntegrable_iff, uIoc_of_le hz,
      integrableOn_indicator_iff measurableSet_Ioi, hs]
    simpa [uIoc_of_le haz.le] using (intervalIntegrable_iff.mp hint)
  · rw [intervalIntegral.integral_of_le hz, hind, integral_indicator measurableSet_Ioi]
    rw [Measure.restrict_restrict measurableSet_Ioi, hs]
    rw [← intervalIntegral.integral_of_le haz.le]
    exact power_integral p a z hp
end Buckling

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main := by
  classical
  intro σ hσ hf p z hp hz
  let s := (hf z).toFinset
  have hs (j : ℕ) : j ∈ s ↔ σ j < z := by simp [s]
  have hsum : (∑' j, (max (z - σ j) 0)^p) = ∑ j ∈ s, (max (z - σ j) 0)^p := by
    apply tsum_eq_sum
    intro j hj
    have hjz : z ≤ σ j := le_of_not_gt (fun h => hj ((hs j).mpr h))
    simp [max_eq_right (sub_nonpos.mpr hjz), Real.zero_rpow (ne_of_gt hp)]
  have hcount (t : ℝ) (ht : t ≤ z) :
      OMA.S_arxiv_2104_11686.spectralCount σ t = ∑ j ∈ s, if σ j < t then (1:ℝ) else 0 := by
    unfold OMA.S_arxiv_2104_11686.spectralCount
    apply tsum_eq_sum
    intro j hj
    have hjt : ¬ σ j < t := fun h => hj ((hs j).mpr (lt_of_lt_of_le h ht))
    simp [hjt]
  rw [hsum]
  calc
    (∑ j ∈ s, (max (z - σ j) 0)^p) =
        ∑ j ∈ s, p * ∫ t in (0:ℝ)..z, if σ j < t then (z-t)^(p-1) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjz := (hs j).mp hj
      rw [max_eq_left (sub_nonneg.mpr hjz.le), (Buckling.term p (σ j) z hp (hσ j) hjz).2]
      field_simp [ne_of_gt hp]
    _ = p * ∫ t in (0:ℝ)..z, ∑ j ∈ s, if σ j < t then (z-t)^(p-1) else 0 := by
      rw [intervalIntegral.integral_finset_sum (fun j hj => (Buckling.term p (σ j) z hp (hσ j) ((hs j).mp hj)).1)]
      rw [Finset.mul_sum]
    _ = p * ∫ t in (0:ℝ)..z, (z-t)^(p-1) * OMA.S_arxiv_2104_11686.spectralCount σ t := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      have htz : t ≤ z := (show t ∈ Icc 0 z by simpa [uIcc_of_le hz.le] using ht).2
      dsimp only
      rw [hcount t htz, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> simp

