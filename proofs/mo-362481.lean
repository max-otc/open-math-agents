import OMAStatements.S_mo_362481
import Mathlib
open ProbabilityTheory MeasureTheory
open scoped NNReal

noncomputable def myP (t : ℝ≥0) : Kernel ℝ ℝ :=
  if t = 0 then Kernel.id else Kernel.deterministic (fun x : ℝ => |x|) measurable_abs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362481.main) := by
  intro h
  have hd : Kernel.deterministic (fun x : ℝ => |x|) measurable_abs ∘ₖ
      Kernel.deterministic (fun x : ℝ => |x|) measurable_abs
      = Kernel.deterministic (fun x : ℝ => |x|) measurable_abs := by
    rw [Kernel.deterministic_comp_deterministic]
    congr 1; funext x; simp
  have key := h myP (by
      intro t; unfold myP; split_ifs
      · infer_instance
      · infer_instance)
    (by simp [myP])
    (by
      intro s t
      unfold myP
      by_cases hs : s = 0
      · subst hs; simp [Kernel.id_comp]
      · by_cases ht : t = 0
        · subst ht; simp [hs, Kernel.comp_id]
        · have : s + t ≠ 0 := by
            intro e; exact hs (by simpa using (add_eq_zero.mp e).1)
          simp [hs, ht, this, hd])
    Real.sin ⟨1, fun x => Real.abs_sin_le_one x⟩ ⟨1, Real.lipschitzWith_sin⟩
    Real.differentiable_sin 1 one_pos
  have e : (fun x : ℝ => ∫ y, Real.sin y ∂(myP 1 x)) = fun x => Real.sin |x| := by
    funext x
    simp [myP, Kernel.deterministic_apply, integral_dirac]
  rw [e] at key
  have hk := (key 0).hasDerivAt
  set d := deriv (fun x : ℝ => Real.sin |x|) 0
  have h1 : HasDerivWithinAt (fun x : ℝ => Real.sin |x|) 1 (Set.Ici 0) 0 := by
    have := (Real.hasDerivAt_sin 0).hasDerivWithinAt (s := Set.Ici 0)
    simp at this
    refine this.congr (fun x hx => ?_) (by simp)
    simp [abs_of_nonneg (show (0:ℝ) ≤ x from hx)]
  have h2 : HasDerivWithinAt (fun x : ℝ => Real.sin |x|) (-1) (Set.Iic 0) 0 := by
    have h0 : HasDerivAt (fun x : ℝ => Real.sin (-x)) (-1) 0 := by
      have := (Real.hasDerivAt_sin (-0)).comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
      simp only [neg_zero, Real.cos_zero, one_mul] at this
      exact this
    refine h0.hasDerivWithinAt.congr (fun x hx => ?_) (by simp)
    simp [abs_of_nonpos (show x ≤ (0:ℝ) from hx)]
  have a := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ h1 hk.hasDerivWithinAt
  have b := (uniqueDiffWithinAt_Iic (0:ℝ)).eq_deriv _ h2 hk.hasDerivWithinAt
  linarith
