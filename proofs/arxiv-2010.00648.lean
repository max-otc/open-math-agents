import OMAStatements.S_arxiv_2010_00648
import Mathlib

namespace ProfileBound
lemma bound (a c d y : ℝ) (hc : 0 < c)
    (h : Real.exp (a - 1) ≤ d * c) :
    y ≤ d * Real.exp (c * y - a) := by
  have ht : c * y ≤ Real.exp (c * y - 1) := by
    have := Real.add_one_le_exp (c * y - 1)
    linarith
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (c * y - a)).le
  have he : Real.exp (a - 1) * Real.exp (c * y - a) =
      Real.exp (c * y - 1) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  rw [he] at hm
  nlinarith
end ProfileBound

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00648.main := by
  intro A B K k hA hB hK₁ hK₂ hk₁ hk₂ h₁ h₂ y hy
  have hK : 0 < K := by linarith
  have hBp : 0 < B := lt_trans (div_pos (by norm_num) hK) hB
  have hkp : 0 < k := by linarith
  have he₁ : Real.exp (A - 1) ≤ K / 2 * B := by
    have hlog : A - 1 ≤ Real.log (K * B / 2) := by linarith
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by positivity)] at he
    nlinarith
  have he₂ : Real.exp (k * A - 1) ≤ 1 * (k * B) := by
    have hlog : k * A - 1 ≤ Real.log (k * B) := by linarith
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (mul_pos hkp hBp)] at he
    simpa using he
  constructor
  · have h := ProfileBound.bound A B (K / 2) y hBp he₁
    simpa [OMA.S_arxiv_2010_00648.profile, neg_sub] using h
  · have h := ProfileBound.bound (k * A) (k * B) 1 y (mul_pos hkp hBp) he₂
    convert h using 1 <;> simp only [one_mul, OMA.S_arxiv_2010_00648.profile]
    congr 1 <;> ring
