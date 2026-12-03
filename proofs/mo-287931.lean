import OMAStatements.S_mo_287931
import Mathlib
open OMA.S_mo_287931
namespace Aux
lemma cover {n : ℕ} (a : Fin n → ℝ) (w s : ℝ)
    (h : (inliers a w s).Nonempty) :
    ∃ i : Fin n, inliers a w s ⊆ inliers a w (a i) := by
  classical
  let T := inliers a w s
  have hk : ∀ j ∈ T, ∃ k : ℤ, s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧
      a j + (k : ℝ) * (2 * Real.pi) ≤ s + w := by
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  choose k hk using hk
  let f (j : Fin n) : ℝ := if hj : j ∈ T then a j + (k j hj : ℝ) * (2 * Real.pi) else 0
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image T f h
  refine ⟨i, ?_⟩
  intro j hj
  change j ∈ T at hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, k j hj - k i hi, ?_⟩
  have hm := hmin j hj
  simp only [f, dif_pos hi, dif_pos hj] at hm
  have hki := hk i hi
  have hkj := hk j hj
  push_cast
  constructor <;> nlinarith
lemma score {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) (b : ℝ) :
    (∑ j ∈ S, Real.cos (a j - b)) ≤ ∑ j ∈ S, Real.cos (a j - (resultant a S).arg) := by
  let z := resultant a S
  have expand (t : ℝ) : (∑ j ∈ S, Real.cos (a j - t)) =
      z.re * Real.cos t + z.im * Real.sin t := by
    simp [z, resultant, Real.cos_sub, Finset.sum_add_distrib, Finset.sum_mul]
  have hr := Complex.norm_mul_cos_arg z
  have hi := Complex.norm_mul_sin_arg z
  rw [expand, expand]
  rw [← hr, ← hi]
  have he (t : ℝ) : ‖z‖ * Real.cos z.arg * Real.cos t +
      ‖z‖ * Real.sin z.arg * Real.sin t = ‖z‖ * Real.cos (z.arg - t) := by
    rw [Real.cos_sub]; ring
  rw [he, he, sub_self, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg z) (Real.cos_le_one _)
end Aux
theorem OMA.solution : type_of% @OMA.S_mo_287931.main := by
  classical
  intro n hn a w hw hw'
  have he : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => (inliers a w (a i)).card) he
  refine ⟨i, ?_, ?_, Aux.score a _⟩
  · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, ?_⟩⟩
    simp only [Int.cast_zero, zero_mul, add_zero]
    exact ⟨le_rfl, le_add_of_nonneg_right hw⟩
  · intro s
    by_cases hs : (inliers a w s).Nonempty
    · obtain ⟨j, hj⟩ := Aux.cover a w s hs
      exact (Finset.card_le_card hj).trans (hmax j (Finset.mem_univ _))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
