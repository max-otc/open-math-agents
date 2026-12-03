import OMAStatements.S_mo_306703
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_306703.main := by
  intro A B C h
  have hi : AffineIndependent ℝ ![A, B, C] :=
    affineIndependent_iff_not_collinear_set.mpr h
  let t : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![A, B, C], hi⟩
  refine ⟨t.circumsphere, ?_, ?_⟩
  · have hm := t.mem_circumsphere
    exact ⟨hm 0, hm 1, hm 2⟩
  · intro S hS
    have ht : affineSpan ℝ (Set.range t.points) = ⊤ := by
      have hd : Module.finrank ℝ (vectorSpan ℝ (Set.range t.points)) = 2 := by
        exact t.independent.finrank_vectorSpan (by simp)
      have hv : vectorSpan ℝ (Set.range t.points) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simpa using hd)
      have hdir : (affineSpan ℝ (Set.range t.points)).direction = ⊤ := by
        simpa only [direction_affineSpan] using hv
      exact?
    have hc : S.center = t.circumcenter := by
      apply t.eq_circumcenter_of_dist_eq (r := S.radius)
      · rw [ht]; trivial
      · intro i
        fin_cases i
        · exact hS.1
        · exact hS.2.1
        · exact hS.2.2
    have hr : S.radius = t.circumradius := by
      have ha := hS.1
      have hb := t.mem_circumsphere 0
      change dist A S.center = S.radius at ha
      change dist A t.circumcenter = t.circumradius at hb
      rw [hc] at ha
      exact ha.symm.trans hb
    rcases S with ⟨c, r⟩
    change c = t.circumcenter at hc
    change r = t.circumradius at hr
    subst c
    subst r
    rfl
