import OMAStatements.S_arxiv_2102_11518
import Mathlib
open OMA.S_arxiv_2102_11518
 theorem OMA.solution : type_of% @OMA.S_arxiv_2102_11518.main := by
  intro E L _ _ _ _ _ _ c Φ n q hc hΦ hq hn
  have hs : embeddingStabilizer (reducedSignature Φ q) ⊓
      embeddingStabilizer (fun τ => τ ∈ Φ) ≤ embeddingStabilizer (signature Φ n q) := by
    intro σ hσ τ
    have hp (τ : E →ₐ[ℚ] L) : σ.toAlgHom.comp τ ∈ Φ ↔ τ ∈ Φ :=
      Iff.of_eq (hσ.2 τ)
    by_cases ht : τ ∈ Φ
    · have hh := hσ.1 τ
      simpa [reducedSignature, signature, ht, (hp τ).2 ht] using hh
    · have ht' : σ.toAlgHom.comp τ ∉ Φ := fun h => ht ((hp τ).1 h)
      have htC : τ.comp c.toAlgHom ∈ Φ := by
        by_contra h
        exact ht ((hΦ τ).2 h)
      have hh := hσ.1 (τ.comp c.toAlgHom)
      have he : q (σ.toAlgHom.comp τ) = q τ := by
        simp only [reducedSignature, if_pos htC, if_pos ((hp _).2 htC)] at hh
        simpa only [← AlgHom.comp_assoc, hq] using hh
      simp [signature, ht, ht', he]
  let e := IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := L)
  change e.symm (OrderDual.toDual (embeddingStabilizer (signature Φ n q))) ≤
    e.symm (OrderDual.toDual (embeddingStabilizer (reducedSignature Φ q))) ⊔
    e.symm (OrderDual.toDual (embeddingStabilizer (fun τ => τ ∈ Φ)))
  rw [← e.symm.map_sup]
  exact e.symm.monotone hs
