import OMAStatements.S_mo_415175
import Mathlib
open scoped NNReal
open OMA.S_mo_415175 in
theorem OMA.solution : type_of% @OMA.S_mo_415175.main := by
  rintro ⟨θ, hc, h0, h⟩
  have hcont : Continuous density := by
    unfold density; fun_prop
  have hpos : 0 < ∫ u in (1:ℝ)..2, density u := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact hcont.intervalIntegrable _ _
    · intro u _
      unfold density; positivity
    · norm_num
  have hd : Φ 2 - Φ 1 = ∫ u in (1:ℝ)..2, density u := by
    unfold Φ
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1) (c := 2)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    ring
  set c := ∫ u in (1:ℝ)..2, density u
  have hlt : ∀ᶠ s in nhdsWithin (0:ℝ≥0) (Set.Ioi 0), (θ s : ℝ) < c := by
    have := (hc.tendsto 0).eventually (gt_mem_nhds (show θ 0 < ⟨c, hpos.le⟩ from by rw [h0]; exact hpos))
    exact (this.filter_mono nhdsWithin_le_nhds).mono (fun s hs => by exact_mod_cast hs)
  obtain ⟨s, hs1, hs2⟩ := (hlt.and self_mem_nhdsWithin).exists
  have hs : 0 < s := hs2
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 (by exact_mod_cast hs)
  have key := h s hs (Real.sqrt s - s)
  have e1 : ((Real.sqrt s - s) + s) / Real.sqrt s = 1 := by field_simp; ring
  have e2 : 2 * ((Real.sqrt s - s) + s) / Real.sqrt s = 2 := by field_simp; ring
  rw [e1, e2, abs_sub_comm, abs_of_pos (by rw [hd]; exact hpos), hd] at key
  linarith
