import OMAStatements.S_mo_106100
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106100.main) := by
  intro H
  have h := H
  dsimp only at h
  have h2 := h (show ((1:ℂ), (0:ℂ)) ∈ ({p : ℂ × ℂ | p.2 = 0} : Set (ℂ × ℂ)) from rfl)
  have h3 := (Submodule.span_le (p := LinearMap.ker (LinearMap.fst ℂ ℂ ℂ - LinearMap.snd ℂ ℂ ℂ))).2 ?_ h2
  · simp at h3
  · rintro p ⟨c, v, c0, hev, hd, rfl⟩
    have him : HasDerivAt (fun t => (c t).im) v.im 0 := (Complex.imCLM.hasFDerivAt (x := c 0)).comp_hasDerivAt (0:ℝ) hd
    have hz : HasDerivAt (fun t : ℝ => (c t).im) 0 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [hev] with t ht
      obtain ⟨g, _, hg⟩ := ht
      rw [hg]
      simp [← Complex.ofReal_div]
    have : v.im = 0 := him.unique hz
    simp [Complex.ext_iff, this]
