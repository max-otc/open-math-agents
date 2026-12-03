import OMAStatements.S_mo_356591
import Mathlib

open MeasureTheory Metric Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_356591.main := by
  intro M _ _ _ _ _ μ _ C hC
  let t : Set (M × ℝ) := {p | 0 < p.2 ∧ IsCompact (closedBall p.1 p.2) ∧
      μ (closedBall p.1 (3 * p.2)) ≤ (C : ENNReal) * μ (closedBall p.1 p.2)}
  have hf : ∀ x ∈ (univ : Set M), ∀ ε > (0:ℝ), ∃ a ∈ t, a.2 ≤ ε ∧ a.1 = x := by
    intro x _ ε hε
    obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds x
    obtain ⟨ρ, hρ, hρK⟩ := Metric.mem_nhds_iff.1 hK
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r ∧ r < min ε (ρ / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε (half_pos hρ))] with r hr using hr
    obtain ⟨r, hr, h1, h2⟩ := ((hC x).and_eventually hev).exists
    have h3 := min_le_right ε (ρ / 2)
    have h4 := min_le_left ε (ρ / 2)
    refine ⟨(x, r), ⟨h1, ?_, hr⟩, by simp only; linarith, rfl⟩
    refine hKc.of_isClosed_subset isClosed_closedBall ?_
    refine (closedBall_subset_ball ?_).trans hρK
    linarith
  obtain ⟨u, hut, huc, hud, hu⟩ := Vitali.exists_disjoint_covering_ae μ univ t C
    (fun p => p.2) (fun p => p.1) (fun p => closedBall p.1 p.2)
    (fun a _ => subset_rfl) (fun a ha => ha.2.2)
    (fun a ha => ⟨a.1, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ ha.1)⟩)
    (fun a _ => isClosed_closedBall) hf
  exact ⟨u, huc, fun p hp => ⟨(hut hp).1, (hut hp).2.1⟩, hud, hu⟩
