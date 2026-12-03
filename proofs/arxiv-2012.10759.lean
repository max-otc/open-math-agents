import OMAStatements.S_arxiv_2012_10759
import Mathlib
open OMA.S_arxiv_2012_10759

namespace OMA.Pf

lemma base (c v : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => Real.sqrt (c^2 + (a*v)^2) ^ 3) 0 0 ∧ Real.sqrt (c^2 + (0*v)^2) ^ 3 = c^3 := by
  have h0 : Real.sqrt (c^2 + (0*v)^2) = c := by simp [Real.sqrt_sq hc.le]
  refine ⟨?_, by rw [h0]⟩
  have h1 : HasDerivAt (fun a : ℝ => c^2 + (a*v)^2) (2 * (0*v)^1 * (1*v)) 0 :=
    (((hasDerivAt_id (0:ℝ)).mul_const v).pow 2).const_add (c^2)
  have hne : c^2 + (0*v)^2 ≠ 0 := by simp; positivity
  have h2 := (hasDerivAt_pow 3 (Real.sqrt (c^2 + (0*v)^2))).comp (0:ℝ) (h1.sqrt hne)
  exact h2.congr_deriv (by simp)

lemma t0 (N c v : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => N / Real.sqrt (c^2 + (a*v)^2) ^ 3) 0 0 := by
  obtain ⟨h, e⟩ := base c v hc
  have := (hasDerivAt_const (0:ℝ) N).div h (by rw [e]; positivity)
  convert this using 1 <;> first | rfl | simp

lemma t2 (c v : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => (a*v) / Real.sqrt (c^2 + (a*v)^2) ^ 3) (v / c^3) 0 := by
  obtain ⟨h, e⟩ := base c v hc
  have := ((hasDerivAt_id (0:ℝ)).mul_const v).div h (by rw [e]; positivity)
  convert this using 1 <;> first | rfl | (rw [e]; simp; field_simp)


lemma sinpos (n j : ℕ) (hj : j ∈ Finset.Ico 1 n) : 0 < chord n j := by
  simp only [Finset.mem_Ico] at hj
  unfold chord halfAngle
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hjp : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have : 0 < Real.sin (Real.pi * j / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hn]
      have : (j:ℝ) < n := by exact_mod_cast hj.2
      nlinarith [Real.pi_pos]
  linarith

lemma refl (n k : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 = 0 := by
  have h : ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3
      = - ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 := by
    conv_lhs => rw [← Finset.sum_nbij' (fun j => n - j) (fun j => n - j)
      (s := Finset.Ico 1 n) (t := Finset.Ico 1 n)
      (f := fun j => Real.sin (2 * k * halfAngle n (n - j)) / Real.sin (halfAngle n (n - j)) ^ 3)
      (g := fun j => Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3)
      (by intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega)
      (by intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega)
      (by intro a ha; simp only [Finset.mem_Ico] at ha; omega)
      (by intro a ha; simp only [Finset.mem_Ico] at ha; omega)
      (by intro a ha; simp only [Finset.mem_Ico] at ha; rfl)]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hc : ((n - j : ℕ) : ℝ) = n - j := by rw [Nat.cast_sub (by omega)]
    have e : halfAngle n (n - j) = Real.pi - halfAngle n j := by
      unfold halfAngle; rw [hc]; field_simp
    have e2 : 2 * (k:ℝ) * halfAngle n (n - j) = (k:ℕ) * (2 * Real.pi) - 2 * k * halfAngle n j := by
      rw [e]; ring
    rw [e2, e, Real.sin_nat_mul_two_pi_sub, Real.sin_pi_sub]; ring
  linarith


lemma sumv (n k : ℕ) (t : ℝ) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 = sk n k * Real.sin t := by
  have hr := refl n k
  have : ∀ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 =
      (1/4) * (Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3) * Real.sin t
      - (1/8) * Real.cos t * (Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3) := by
    intro j hj
    have hp := sinpos n j hj
    unfold chord at hp
    unfold verticalDifference chord delay
    rw [Real.sin_add, show 2 * (k:ℝ) * halfAngle n j = 2 * (k * halfAngle n j) by ring,
      Real.sin_two_mul, Real.cos_two_mul]
    have hs : Real.sin (halfAngle n j) ≠ 0 := by linarith
    have := Real.sin_sq_add_cos_sq (k * halfAngle n j)
    field_simp
    rw [show Real.cos (k * halfAngle n j) ^ 2 = 1 - Real.sin (k * halfAngle n j) ^ 2 by linarith]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, hr]
  unfold sk; ring

end OMA.Pf

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759.main := by
  intro n k t i hn
  have hc : ∀ j ∈ Finset.Ico 1 n, 0 < chord n j := fun j hj => OMA.Pf.sinpos n j hj
  fin_cases i
  · have := HasDerivAt.sum (u := Finset.Ico 1 n)
      (A := fun j a => (1 - Real.cos (2 * halfAngle n j)) / Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      (fun j hj => OMA.Pf.t0 _ _ _ (hc j hj))
    convert this using 1 <;> first | rfl | simp [verticalForce, numerator, funext_iff, Finset.sum_apply]
  · have := HasDerivAt.sum (u := Finset.Ico 1 n)
      (A := fun j a => (-Real.sin (2 * halfAngle n j)) / Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      (fun j hj => OMA.Pf.t0 _ _ _ (hc j hj))
    convert this using 1 <;> first | rfl | simp [verticalForce, numerator, funext_iff, Finset.sum_apply]
  · have := HasDerivAt.sum (u := Finset.Ico 1 n)
      (A := fun j a => (a * verticalDifference n k j t) / Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      (fun j hj => OMA.Pf.t2 (chord n j) _ (hc j hj))
    rw [OMA.Pf.sumv n k t hn] at this
    convert this using 1 <;> first | rfl | simp [verticalForce, numerator, funext_iff, Finset.sum_apply]

