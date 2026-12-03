import OMAStatements.S_mo_306963
import Mathlib
open Real OMA.S_mo_306963
namespace ArcProof
lemma zero_iff {n} (p q : V n) : pd p q = π / 2 ↔ inner ℝ p q = 0 := by
  simp [pd, Real.arccos_eq_pi_div_two]
lemma arc_inner {n} (p q : V n) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h : inner ℝ p q = 0) (s t : ℝ) :
    inner ℝ (arc p q s) (arc p q t) = cos (t-s) := by
  have h' : inner ℝ q p = 0 := by rw [real_inner_comm, h]
  simp [arc, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hp, hq, h, h', Real.cos_sub]
  <;> ring
end ArcProof
theorem OMA.solution : type_of% @OMA.S_mo_306963.main := by
  intro n hn p hp
  constructor
  · ext q
    simp only [Set.mem_setOf_eq, ArcProof.zero_iff]
  intro q hq hd
  have h := (ArcProof.zero_iff p q).mp hd
  refine ⟨by simp [arc], by simp [arc], ?_, ?_, ?_⟩
  · intro t
    have hi := ArcProof.arc_inner p q hp hq h t t
    rw [real_inner_self_eq_norm_sq] at hi
    simp only [sub_self, cos_zero] at hi
    nlinarith [norm_nonneg (arc p q t)]
  · intro s t hs hst ht
    have h0 : 0 ≤ t-s := sub_nonneg.mpr hst
    have hhalf : t-s ≤ π/2 := by linarith
    have hc : 0 ≤ cos (t-s) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf⟩
    rw [pd, ArcProof.arc_inner p q hp hq h, abs_of_nonneg hc,
      Real.arccos_cos h0 (by linarith [Real.pi_pos])]
  · intro t ht
    have hb : arccos |inner ℝ p (arc p q t)| ≤ π/2 := by
      exact Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
    exact lt_of_le_of_lt hb ht
