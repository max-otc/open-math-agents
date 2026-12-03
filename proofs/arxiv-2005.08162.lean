import OMAStatements.S_arxiv_2005_08162
import Mathlib

open OMA.S_arxiv_2005_08162

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08162.main := by
  intro K _ δ t₁ t₂ l₁ l₂ hδ ht
  dsimp only
  have hd : (δ ^ 2 - 1) * (t₁.1 * t₂.2 - t₁.2 * t₂.1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hδ) ht
  intro x
  constructor
  · rintro ⟨h₁, h₂⟩
    simp only [closureBracket] at h₁ h₂
    apply Prod.ext
    · apply (eq_div_iff hd).mpr
      linear_combination (t₂.1 + t₂.2 * δ) * h₁ - (t₁.1 + t₁.2 * δ) * h₂
    · apply (eq_div_iff hd).mpr
      linear_combination (t₁.1 * δ + t₁.2) * h₂ - (t₂.1 * δ + t₂.2) * h₁
  · intro hx
    subst x
    constructor <;> simp only [closureBracket, Prod.fst, Prod.snd]
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      apply (div_eq_iff hd).mpr
      ring
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      apply (div_eq_iff hd).mpr
      ring
