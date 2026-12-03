import OMAStatements.S_mo_290294
import Mathlib

namespace Aux290294
lemma third {U V : Type*} (g : U → V) (A B : Set U)
    (hAB : A ≠ B) (hi : g '' A = g '' B) :
    ∃ C : Set U, C ≠ A ∧ C ≠ B ∧ g '' C = g '' A := by
  classical
  have step : ∀ (A B : Set U), g '' A = g '' B →
      (∃ y, y ∈ B ∧ y ∉ A) →
      ∃ C : Set U, C ≠ A ∧ C ≠ B ∧ g '' C = g '' A := by
    intro A B hi hy
    obtain ⟨y, hyB, hyA⟩ := hy
    have hyim : g y ∈ g '' A := hi.symm ▸ Set.mem_image_of_mem g hyB
    obtain ⟨z, hzA, hzy⟩ := hyim
    let C := insert y A
    let D := insert y (A \ {z})
    have hCA : C ≠ A := by
      intro h
      exact hyA (h ▸ (Set.mem_insert y A))
    have hDA : D ≠ A := by
      intro h
      exact hyA (h ▸ (Set.mem_insert y (A \ {z})))
    have hCD : C ≠ D := by
      intro h
      have hzC : z ∈ C := Set.mem_insert_of_mem y hzA
      have hzD : z ∈ D := h ▸ hzC
      rcases hzD with h | h
      · exact hyA (h ▸ hzA)
      · exact h.2 (by simp)
    have hCi : g '' C = g '' A := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with rfl | hx
        · exact ⟨z, hzA, hzy⟩
        · exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, Or.inr hx, rfl⟩
    have hDi : g '' D = g '' A := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with rfl | hx
        · exact ⟨z, hzA, hzy⟩
        · exact ⟨x, hx.1, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        by_cases hxz : x = z
        · subst x
          exact ⟨y, Or.inl rfl, hzy.symm⟩
        · exact ⟨x, Or.inr ⟨hx, by simpa using hxz⟩, rfl⟩
    by_cases hCB : C = B
    · exact ⟨D, hDA, fun h => hCD (hCB.trans h.symm), hDi⟩
    · exact ⟨C, hCA, hCB, hCi⟩
  by_cases h : ∃ y, y ∈ B ∧ y ∉ A
  · exact step A B hi h
  · have h' : ∃ y, y ∈ A ∧ y ∉ B := by
      by_contra hn
      apply hAB
      ext x
      constructor <;> intro hx
      · by_contra hb
        exact hn ⟨x, hx, hb⟩
      · by_contra ha
        exact h ⟨x, hx, ha⟩
    obtain ⟨C, hCB, hCA, hCi⟩ := step B A hi.symm h'
    exact ⟨C, hCA, hCB, hCi.trans hi.symm⟩
end Aux290294

open CategoryTheory OMA.S_mo_290294

theorem OMA.solution : type_of% @OMA.S_mo_290294.main := by
  intro T G e X Y f a b hab hf
  let ex := (e.app X).toEquiv
  let ey := (e.app Y).toEquiv
  have nat (a : T.obj X) : ey (T.map f a) = (fun x => G.map f x) '' ex a := by
    have h := congrArg (fun k => k a) (e.hom.naturality f)
    exact h
  have hi : (fun x => G.map f x) '' ex a = (fun x => G.map f x) '' ex b := by
    rw [← nat, ← nat, hf]
  obtain ⟨C, hCa, hCb, hCi⟩ := Aux290294.third (fun x => G.map f x)
    (ex a) (ex b) (fun h => hab (ex.injective h)) hi
  refine ⟨ex.symm C, ?_, ?_, ?_⟩
  · intro h
    apply hCa
    exact (ex.apply_symm_apply C).symm.trans (congrArg ex h)
  · intro h
    apply hCb
    exact (ex.apply_symm_apply C).symm.trans (congrArg ex h)
  · apply ey.injective
    rw [nat, nat]
    exact (congrArg (fun S => (fun x => G.map f x) '' S)
      (ex.apply_symm_apply C)).trans hCi
