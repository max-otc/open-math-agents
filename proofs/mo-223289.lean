import OMAStatements.S_mo_223289
import Mathlib

open Set Metric MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_223289.main := by
  intro a b r hr
  set d := dist a b with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hf : Continuous (fun p : ℂ × ℂ => dist p.1 p.2) := by fun_prop
  have hP : IsOpen (ball a r ×ˢ ball b r) := isOpen_ball.prod isOpen_ball
  set μ := Measure.map (fun p : ℂ × ℂ => dist p.1 p.2)
      (volume.restrict (ball a r ×ˢ ball b r)) with hμ
  have hμU : ∀ U : Set ℝ, IsOpen U → μ U = volume ((fun p : ℂ × ℂ => dist p.1 p.2) ⁻¹' U ∩ (ball a r ×ˢ ball b r)) := by
    intro U hU
    rw [hμ, Measure.map_apply hf.measurable hU.measurableSet,
      Measure.restrict_apply (hU.preimage hf).measurableSet]
  apply Subset.antisymm
  · intro x hx
    by_contra hxn
    have hc : IsOpen (Icc (max 0 (d - 2 * r)) (d + 2 * r))ᶜ := isClosed_Icc.isOpen_compl
    rw [Measure.mem_support_iff_forall] at hx
    have := hx _ (hc.mem_nhds hxn)
    rw [hμU _ hc] at this
    have he : (fun p : ℂ × ℂ => dist p.1 p.2) ⁻¹' (Icc (max 0 (d - 2 * r)) (d + 2 * r))ᶜ ∩ (ball a r ×ˢ ball b r) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨p, q⟩ ⟨h0, h1, h2⟩
      simp only [mem_ball, mem_preimage, mem_compl_iff, mem_Icc] at h0 h1 h2
      apply h0
      have t1 := dist_triangle a p q
      have t2 := dist_triangle p a b
      have t3 := dist_triangle a q b
      have t4 := dist_triangle p b q
      have t5 := dist_triangle p q b
      refine ⟨max_le dist_nonneg ?_, ?_⟩ <;> linarith [dist_comm b q, dist_comm p a, dist_comm a q, dist_comm p b, dist_comm q b, dist_comm a p]
    rw [he] at this
    simp at this
  · have hcl : IsClosed (μ.support) := Measure.isClosed_support
    have hIoo : Ioo (max 0 (d - 2 * r)) (d + 2 * r) ⊆ μ.support := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx1
      have hx3 : d - 2 * r < x := lt_of_le_of_lt (le_max_right _ _) hx1
      obtain ⟨u, hu, hbu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ b = a + (d : ℂ) * u := by
        by_cases h : d = 0
        · exact ⟨1, by simp, by rw [h]; have := dist_eq_zero.mp (hd ▸ h); simp [this]⟩
        · refine ⟨(b - a) / d, ?_, ?_⟩
          · rw [norm_div, ← dist_eq_norm_sub', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd0]
            exact div_self h
          · have : (d : ℂ) ≠ 0 := by exact_mod_cast h
            field_simp; ring
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨V, hVU, hV, hxV⟩ := _root_.mem_nhds_iff.mp hU
      refine lt_of_lt_of_le ?_ (measure_mono hVU)
      rw [hμU V hV]
      apply IsOpen.measure_pos _ ((hV.preimage hf).inter hP)
      refine ⟨(a + (-((x - d) / 2) : ℝ) * u, b + (((x - d) / 2 : ℝ) : ℂ) * u), ?_, ?_, ?_⟩
      · show dist _ _ ∈ V
        have : dist (a + (-((x - d) / 2) : ℝ) * u) (b + (((x - d) / 2 : ℝ) : ℂ) * u) = x := by
          rw [dist_eq_norm, hbu]
          have : a + ((-((x - d) / 2) : ℝ) : ℂ) * u - (a + (d : ℂ) * u + (((x - d) / 2 : ℝ) : ℂ) * u) = ((-x : ℝ) : ℂ) * u := by
            push_cast; ring
          rw [this, norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hx0, mul_one]
        rw [this]; exact hxV
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, mul_one, abs_neg, abs_lt]
        constructor <;> linarith
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, mul_one, abs_lt]
        constructor <;> linarith
    have := closure_minimal hIoo hcl
    rw [closure_Ioo (by
      have := max_lt (show (0:ℝ) < d + 2 * r by positivity) (show d - 2 * r < d + 2 * r by linarith)
      exact this.ne)] at this
    exact this
