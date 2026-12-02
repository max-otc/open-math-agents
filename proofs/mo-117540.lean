import OMAStatements.S_mo_117540
import Mathlib
theorem OMA.disproof_aux : True := trivial
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by
  rintro ⟨P, h1, h2⟩
  have hs : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)
  have hc : Continuous (fun x : ℝ => x ^ 3) := by fun_prop
  have hsurj : Function.Surjective (fun x : ℝ => x ^ 3) := by
    intro y
    have h1' : Filter.Tendsto (fun x : ℝ => x ^ 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨max b 1, fun a ha => by
        have : 1 ≤ a := le_trans (le_max_right _ _) ha
        have : b ≤ a := le_trans (le_max_left _ _) ha
        nlinarith [sq_nonneg a]⟩
    have h2' : Filter.Tendsto (fun x : ℝ => x ^ 3) Filter.atBot Filter.atBot :=
      Filter.tendsto_atBot_atBot.2 fun b => ⟨min b (-1), fun a ha => by
        have : a ≤ -1 := le_trans ha (min_le_right _ _)
        have : a ≤ b := le_trans ha (min_le_left _ _)
        nlinarith [sq_nonneg a]⟩
    have := hc.surjective h1' h2'
    exact this y
  let e := (hs.orderIsoOfSurjective _ hsurj).toHomeomorph
  have he : ∀ x, e x = x ^ 3 := fun x => rfl
  have a := h1 (ContinuousMap.id ℝ) e
  have b := (h2 (ContinuousMap.id ℝ) contDiff_id).2 (fun x => by simp)
  have c : ContDiff ℝ ⊤ ((⟨e, e.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ)) := by
    show ContDiff ℝ ⊤ (fun x => e x)
    simp only [he]; fun_prop
  have hd := (h2 _ c).1 (a.2 ?_)
  · have := hd 0
    have e2 : (⇑((⟨e, e.continuous⟩ : C(ℝ, ℝ)).comp (ContinuousMap.id ℝ))) = fun x => x ^ 3 := by
      funext x; exact he x
    rw [e2] at this
    simp at this
  · exact (h2 _ contDiff_id).2 (fun x => by simp)
