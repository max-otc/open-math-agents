import OMAStatements.S_mo_417131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417131.main := by
  rintro ⟨V, hc, hd, h1, h2⟩
  have hf : Continuous fun t : ℝ => (V (t, 0)).2 :=
    continuous_snd.comp (hc.comp (Continuous.prodMk continuous_id continuous_const))
  have e := hd (0, 0)
  simp [OMA.S_mo_417131.deck, OMA.S_mo_417131.linearPart] at e
  have e2 : (V (1, 0)).2 = -(V (0, 0)).2 := by
    have := congrArg Prod.snd e
    simpa using this
  have hz : ∀ t, (V (t, 0)).2 ≠ 0 → True := fun _ _ => trivial
  have h0 := h2 (0, 0)
  rw [h1] at h0
  have hs : ∀ c, (V (c, 0)).2 = 0 → False := by
    intro c hc0
    have := h2 (c, 0)
    rw [h1, hc0] at this
    norm_num at this
  have : (V (0,0)).2 = 1 ∨ (V (0,0)).2 = -1 := by
    have : ((V (0,0)).2 - 1) * ((V (0,0)).2 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · have : (0:ℝ) ∈ Set.Icc ((V (1,0)).2) ((V (0,0)).2) := by
      constructor <;> linarith
    obtain ⟨c, _, hc0⟩ := intermediate_value_Icc' (zero_le_one) hf.continuousOn this
    exact hs c hc0
  · have : (0:ℝ) ∈ Set.Icc ((V (0,0)).2) ((V (1,0)).2) := by
      constructor <;> linarith
    obtain ⟨c, _, hc0⟩ := intermediate_value_Icc (zero_le_one) hf.continuousOn this
    exact hs c hc0
