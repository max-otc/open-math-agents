import OMAStatements.S_mo_230591
import Mathlib
open OMA.S_mo_230591
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230591.main) := by
  intro h
  have ht : ∀ s, tangent (fun s _ => s) s = fun _ => 1 := by
    intro s; funext x; simp [tangent]
  have hd : ∀ s t, energyDensity (tangent (fun s (_:ℝ) => s) s) (tangent (fun s (_:ℝ) => s) t) = fun _ => 0 := by
    intro s t; funext x; simp [ht, energyDensity]
  have := h (fun s _ => s) (contDiff_fst) 
    (Function.LeftInverse.isEmbedding (f := fun g : ℝ → ℝ => g 0) (fun _ => rfl) (continuous_apply 0) (continuous_pi fun _ => continuous_id))
    (by intro s t; rw [hd]; exact MeasureTheory.integrable_zero _ _ _) 0 (by rw [ht]; intro e; have := congrFun e 0; simp at this)
  rw [hd] at this
  simp at this
