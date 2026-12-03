import OMAStatements.S_mo_416702
import Mathlib

namespace OMA.Disp416702
open OMA.S_mo_416702 Polynomial

lemma thr_nonneg (b : ProjectiveLine → ℝ) : 0 ≤ threshold b := by
  unfold threshold
  exact Real.sSup_nonneg (fun x hx => hx.1)

lemma thr_le (c : ℝ) (hc : 0 < c) (m : ℕ) (hm : 0 < m) :
    threshold (boundary c m ((X : ℂ[X]) ^ m)) ≤ 1 / (m : ℝ) := by
  unfold threshold
  refine csSup_le ⟨0, le_refl (0:ℝ), fun z => by simp⟩ ?_
  rintro t ⟨ht0, ht⟩
  have h := ht (some 0)
  have hr : ((X : ℂ[X]) ^ m).rootMultiplicity 0 = m := by
    have := Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ) m
    simpa using this
  simp only [boundary, sectionDivisor, hr, if_true] at h
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hmpos]
  have h2 := mul_nonneg ht0 hc.le
  rw [mul_add] at h
  linarith

end OMA.Disp416702

open OMA.S_mo_416702 OMA.Disp416702 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416702.main) := by
  intro h
  have hpos := h (1/2) (by norm_num) (by norm_num)
  set S := thresholds (1/2 : ℝ)
  have hbdd : BddBelow S := ⟨0, by
    rintro t ⟨m, s, -, -, -, rfl⟩
    exact thr_nonneg _⟩
  have key : ∀ m : ℕ, 0 < m → sInf S ≤ 1 / (m : ℝ) := by
    intro m hm
    refine le_trans (csInf_le hbdd ⟨m, (X : ℂ[X]) ^ m, hm, by simp, by simp, rfl⟩) ?_
    exact thr_le _ (by norm_num) m hm
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / sInf S)
  have hnpos : 0 < n := by
    have : (0:ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  have := key n hnpos
  have hnr : (0:ℝ) < n := by exact_mod_cast hnpos
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hnr] at this
  rw [mul_comm] at this
  linarith
