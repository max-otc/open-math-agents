import OMAStatements.S_arxiv_2102_09040
import Mathlib
open OMA.S_arxiv_2102_09040
 theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09040.main := by
  intro γ z hz hc
  have hl (t : unitInterval) : (liftedAngle γ z hz t : Real.Angle) = direction γ z hz t := by
    exact congrFun ((AddCircle.isCoveringMap_coe (2 * Real.pi : ℝ)).liftPath_lifts (direction γ z hz) (γ 0 - z).arg rfl) t
  have he : (windingAngle γ z hz : Real.Angle) = 0 := by
    change (liftedAngle γ z hz 1 : Real.Angle) - (liftedAngle γ z hz 0 : Real.Angle) = 0
    rw [hl, hl]
    have hd : direction γ z hz 1 = direction γ z hz 0 := by
      simp only [direction, ContinuousMap.coe_mk, hc]
    exact sub_eq_zero.mpr hd
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp he
  exact ⟨k, by simpa [zsmul_eq_mul, mul_comm] using hk.symm⟩
