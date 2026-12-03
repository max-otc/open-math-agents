import OMAStatements.S_mo_223016
import Mathlib
namespace OMA.S_mo_223016

def F (p : V) : ℝ := 1 + (p.2.1*Real.cos p.1 + p.2.2*Real.sin p.1)^2/2

lemma F_line (t x y : ℝ) : (fun s : ℝ => F (t,s*x,s*y)) = fun s => 1 + s^2*(x*Real.cos t + y*Real.sin t)^2/2 := by
  funext s; simp only [F]; ring

lemma dd (c : ℝ) : deriv (deriv (fun s : ℝ => 1 + s^2*c/2)) 0 = c := by
  have h : deriv (fun s : ℝ => 1 + s^2*c/2) = fun s => s*c := by
    funext s
    have : HasDerivAt (fun s : ℝ => 1 + s^2*c/2) (s*c) s := by
      have := (((hasDerivAt_pow 2 s).mul_const c).div_const 2).const_add 1
      refine this.congr_deriv ?_
      simp; ring
    exact this.deriv
  rw [h]
  have : HasDerivAt (fun s : ℝ => s*c) c 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const c
  exact this.deriv

lemma d1 (c : ℝ) : deriv (fun s : ℝ => 1 + s^2*c/2) 0 = 0 := by
  have : HasDerivAt (fun s : ℝ => 1 + s^2*c/2) (0*c) 0 := by
    have := (((hasDerivAt_pow 2 (0:ℝ)).mul_const c).div_const 2).const_add 1
    refine this.congr_deriv ?_
    simp
  simpa using this.deriv

lemma KF (t : ℝ) (a b : V) : K F t a b = -((a.1*b.2.1-b.1*a.2.1)*Real.cos t + (a.1*b.2.2-b.1*a.2.2)*Real.sin t)^2 := by
  unfold K
  rw [F_line, dd]

theorem OMA.disproof_aux : ¬ (type_of% @OMA.S_mo_223016.main) := by
  intro h
  have key := h F ?_ ?_ ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := key
    have h0 := (hv 0).2 axis (0,1,0) (by simp [frame, dot, axis])
    have h1 := (hv (Real.pi/2)).2 axis (0,0,1) (by simp [frame, dot, axis])
    have hf := (hv 0).1
    rw [KF, KF] at h0 h1
    simp [axis] at h0 h1
    simp only [frame, dot, axis] at hf
    obtain ⟨_, h2, _⟩ := hf
    nlinarith [sq_nonneg v.1, sq_abs v.2.1, sq_abs v.2.2, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) h0, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) h1]
  · unfold F
    fun_prop
  · intro p; unfold F; positivity
  · intro t; simp [F]
  · intro t x y; rw [F_line]; exact d1 _
  · refine ⟨fun t => (0, Real.cos t, Real.sin t), ?_, ?_⟩
    · fun_prop
    · intro t
      refine ⟨by simp [frame, dot, axis]; nlinarith [Real.cos_sq_add_sin_sq t], ?_⟩
      intro a b hab
      rw [KF, KF]
      obtain ⟨ha, hb, hab⟩ := hab
      simp only [frame, dot, axis] at *
      have hc := Real.cos_sq_add_sin_sq t
      have L : (a.1*b.2.1-b.1*a.2.1)^2 + (a.1*b.2.2-b.1*a.2.2)^2 ≤ 1 := by
        nlinarith [sq_nonneg (a.2.1*b.2.2-a.2.2*b.2.1)]
      nlinarith [sq_nonneg ((a.1*b.2.1-b.1*a.2.1)*Real.sin t - (a.1*b.2.2-b.1*a.2.2)*Real.cos t)]
end OMA.S_mo_223016

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223016.main) := OMA.S_mo_223016.OMA.disproof_aux
