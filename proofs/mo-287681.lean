import OMAStatements.S_mo_287681
import Mathlib
open Set OMA.S_mo_287681
namespace LocalProof
lemma whole : holDomain (univ : Set ℂ) := by
  refine ⟨isOpen_univ, isConnected_univ, ?_⟩
  intro K hK hc
  have closed : IsClosed (hull univ {g | DifferentiableOn ℂ g univ} K) := by
    have eq : hull univ {g | DifferentiableOn ℂ g univ} K =
        ⋂ (g : ℂ → ℂ) (_ : DifferentiableOn ℂ g univ) (r : ℝ)
          (_ : ∀ w ∈ K, ‖g w‖ ≤ r), {z | ‖g z‖ ≤ r} := by
      ext z
      simp [hull]
    rw [eq]
    apply isClosed_iInter; intro g
    apply isClosed_iInter; intro hg
    apply isClosed_iInter; intro r
    apply isClosed_iInter; intro hr
    exact isClosed_le ((differentiableOn_univ.mp hg).continuous.norm) continuous_const
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  apply (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset closed
  intro z hz
  have h := hz.2 id differentiable_id.differentiableOn r (by
    intro w hw
    simpa [Metric.mem_closedBall, dist_zero_right] using hr hw)
  simpa [Metric.mem_closedBall, dist_zero_right] using h
lemma transport (D : Set ℂ) (F G : Set (ℂ → ℂ)) (e : ℂ ≃ₜ ℂ)
    (hF : F = (fun g => g ∘ e) '' G) (h : convexFor D F) : convexFor (e '' D) G := by
  intro K hK hc
  have hs : e ⁻¹' K ⊆ D := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hK hx
    exact e.injective he ▸ hy
  have hk : IsCompact (e ⁻¹' K) := by
    exact e.isCompact_preimage.mpr hc
  have eq : hull (e '' D) G K = e '' hull D F (e ⁻¹' K) := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      intro f hf r hr
      rw [hF] at hf
      obtain ⟨g, hg, rfl⟩ := hf
      apply hz g hg r
      intro w hw
      simpa using hr (e.symm w) (by simpa)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem e hx.1, ?_⟩
      intro g hg r hr
      exact hx.2 (g ∘ e) (hF ▸ mem_image_of_mem (fun g => g ∘ e) hg) r
        (fun w hw => hr (e w) hw)
  rw [eq]
  exact (h _ hs hk).image e.continuous
end LocalProof

theorem OMA.solution : type_of% @OMA.S_mo_287681.main := by
  constructor
  · have him : (fun z : ℂ => z ^ 2) '' univ = univ := by
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < (2 : ℕ))
      exact ⟨w, mem_univ _, hw⟩
    refine ⟨univ, fun z => z ^ 2, LocalProof.whole,
      (differentiable_id.pow 2).differentiableOn, ?_, ?_⟩
    · rw [him]; exact LocalProof.whole
    · intro hi
      have he := hi (mem_univ (1 : ℂ)) (mem_univ (-1 : ℂ)) (by norm_num)
      norm_num at he
  · exact LocalProof.transport
