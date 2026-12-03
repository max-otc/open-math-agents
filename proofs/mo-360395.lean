import OMAStatements.S_mo_360395
import Mathlib

namespace OMAX
open Set MeasureTheory OMA.S_mo_360395

lemma exists_of_ae {P : ℝ → Prop} (h : ∀ᵐ t, P t) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, P t := by
  have h1 := ae_restrict_of_ae (s := Ioo a b) h
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioo a b)), t ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  haveI : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.2 (by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; simp [hab])
  obtain ⟨t, ht1, ht2⟩ := (h2.and h1).exists
  exact ⟨t, ht1, ht2⟩

noncomputable def u : ℝ × ℝ → ℝ := fun p => if 0 < p.2 then 1 else 0

lemma slit_bdd : volume slit < ⊤ := by
  apply Bornology.IsBounded.measure_lt_top
  apply (Metric.isBounded_Icc (-1 : ℝ × ℝ) 1).subset
  intro p hp
  simp only [slit, disk, mem_setOf_eq] at hp
  obtain ⟨hp, -⟩ := hp
  have h1 : p.1 ^ 2 < 1 := by nlinarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 < 1 := by nlinarith [sq_nonneg p.1]
  refine ⟨?_, ?_⟩ <;> rw [Prod.le_def] <;> simp <;> constructor <;> nlinarith

lemma hu : H1 slit u := by
  haveI : IsFiniteMeasure (volume.restrict slit) := ⟨by simpa using slit_bdd⟩
  refine ⟨?_, fun _ => 0, fun _ => 0, MemLp.zero, MemLp.zero, ?_, ?_⟩
  · apply MemLp.of_bound _ 1
    · exact Filter.Eventually.of_forall (fun p => by unfold u; split_ifs <;> simp)
    · exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        measurable_const measurable_const).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun y => ?_)
    refine ⟨fun _ => if 0 < y then 1 else 0, Filter.Eventually.of_forall (fun t => rfl),
      continuousOn_const, fun a b _ _ => ⟨intervalIntegrable_const, by simp⟩⟩
  · refine Filter.Eventually.of_forall (fun x => ?_)
    refine ⟨fun y => u (x, y), Filter.Eventually.of_forall (fun t => rfl), ?_, ?_⟩
    · intro y hy
      simp only [slit, mem_setOf_eq] at hy
      apply ContinuousAt.continuousWithinAt
      rcases lt_or_gt_of_ne hy.2 with h | h
      · apply (continuousAt_const (y := (0:ℝ))).congr
        filter_upwards [Iio_mem_nhds h] with z hz
        simp only [u]; rw [if_neg (by simp at hz; linarith)]
      · apply (continuousAt_const (y := (1:ℝ))).congr
        filter_upwards [Ioi_mem_nhds h] with z hz
        simp only [u]; rw [if_pos (by simpa using hz)]
    · intro a b hab hs
      refine ⟨intervalIntegrable_const, ?_⟩
      simp only [intervalIntegral.integral_zero, u]
      have ha := hs (left_mem_Icc.2 hab)
      have hb := hs (right_mem_Icc.2 hab)
      simp only [slit, mem_setOf_eq] at ha hb
      by_cases h0 : 0 < a
      · rw [if_pos h0, if_pos (by linarith)]; simp
      · have ha' : a < 0 := lt_of_le_of_ne (not_lt.1 h0) ha.2
        by_cases h1 : 0 < b
        · exfalso
          have := hs ⟨ha'.le, h1.le⟩
          simp [slit] at this
        · rw [if_neg h0, if_neg h1]; simp

end OMAX

open Set MeasureTheory OMA.S_mo_360395 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360395.main) := by
  intro h
  obtain ⟨v, ⟨_, gx, gy, _, _, _, hvert⟩, hEq⟩ := h OMAX.u OMAX.hu
  obtain ⟨x, hx, w, hw, hwc, -⟩ := OMAX.exists_of_ae hvert (show (-1:ℝ) < 1 by norm_num)
  have hx2 : x ^ 2 < 1 := by have := hx.1; have := hx.2; nlinarith
  have hs : MeasurableSet {y : ℝ | (x, y) ∈ disk} := by
    simp only [disk, mem_setOf_eq]; exact measurableSet_lt (by fun_prop) measurable_const
  have h0 : (0:ℝ) ∈ {y : ℝ | (x, y) ∈ disk} := by show x^2 + 0^2 < 1; linarith
  obtain ⟨δ, δpos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hwc 0 h0) (1/4) (by norm_num)
  have hw' := (ae_restrict_iff' hs).1 hw
  have ρpos : 0 < min δ (1 - x^2) := lt_min δpos (by linarith)
  obtain ⟨t, ht, htP⟩ := OMAX.exists_of_ae hw' ρpos
  obtain ⟨t', ht', htP'⟩ := OMAX.exists_of_ae hw' (show -min δ (1 - x^2) < 0 by linarith)
  have hm1 : min δ (1 - x^2) ≤ δ := min_le_left _ _
  have hm2 : min δ (1 - x^2) ≤ 1 - x^2 := min_le_right _ _
  simp only [mem_Ioo] at ht ht'
  have ht1 : -δ < t' := by linarith [ht'.1]
  have ht2 : -(1 - x^2) < t' := by linarith [ht'.1]
  have ht3 : t < δ := by linarith [ht.2]
  have ht4 : t < 1 - x^2 := by linarith [ht.2]
  have tin : x ^ 2 + t ^ 2 < 1 := by nlinarith [ht.1, sq_nonneg x]
  have tin' : x ^ 2 + t' ^ 2 < 1 := by nlinarith [ht'.2, sq_nonneg x]
  have e1 := htP (show x^2 + t^2 < 1 from tin)
  have e2 := htP' (show x^2 + t'^2 < 1 from tin')
  simp only at e1 e2
  rw [hEq (show (x, t) ∈ slit from ⟨show x^2 + t^2 < 1 from tin, show t ≠ 0 from ht.1.ne'⟩)] at e1
  rw [hEq (show (x, t') ∈ slit from ⟨show x^2 + t'^2 < 1 from tin', show t' ≠ 0 from ht'.2.ne⟩)] at e2
  simp only [OMAX.u] at e1 e2
  rw [if_pos (show (0:ℝ) < t from ht.1)] at e1
  rw [if_neg (by linarith)] at e2
  have d1 := hδ (show x^2 + t^2 < 1 from tin) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have d2 := hδ (show x^2 + t'^2 < 1 from tin') (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  rw [← e1, Real.dist_eq, abs_lt] at d1
  rw [← e2, Real.dist_eq, abs_lt] at d2
  obtain ⟨_, _⟩ := d1; obtain ⟨_, _⟩ := d2
  linarith
