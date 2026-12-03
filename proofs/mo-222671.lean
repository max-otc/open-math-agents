import OMAStatements.S_mo_222671
import Mathlib

namespace MyP
def T : Type := ℂ
instance : AddCommGroup T := inferInstanceAs (AddCommGroup ℂ)
instance : Module ℂ T := inferInstanceAs (Module ℂ ℂ)
instance : LieRing T where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp
instance : LieAlgebra ℂ T where
  lie_smul _ _ _ := by simp [Bracket.bracket]
instance : FiniteDimensional ℂ T := inferInstanceAs (FiniteDimensional ℂ ℂ)
instance : IsLieAbelian T := ⟨fun _ _ => rfl⟩
lemma br (x y : T) : ⁅x, y⁆ = 0 := rfl
end MyP

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222671.main) := by
  intro h
  have hs := h ℂ MyP.T (by
    intro b hb _
    refine ⟨0, fun x y => ?_⟩
    rw [MyP.br]
    have h1 : ∀ x y : ℂ, b x y = 0 := by
      intro x y
      have e1 : (x : MyP.T) = x • ((1 : ℂ) : MyP.T) := by
        show x = x * 1
        simp
      have e2 : (y : MyP.T) = y • ((1 : ℂ) : MyP.T) := by
        show y = y * 1
        simp
      have h0 := hb ((1 : ℂ) : MyP.T)
      calc b x y = b (x • ((1 : ℂ) : MyP.T)) (y • ((1 : ℂ) : MyP.T)) := by rw [← e1, ← e2]
        _ = 0 := by
          erw [map_smul, map_smul, LinearMap.smul_apply, h0]; simp
    exact h1 x y)
  have h2 := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable (R := ℂ) (L := MyP.T) ⊤
  have h3 : (⊤ : LieIdeal ℂ MyP.T) = ⊥ := h2
  have h4 : ((1 : ℂ) : MyP.T) ∈ (⊤ : LieIdeal ℂ MyP.T) := trivial
  rw [h3] at h4
  have h5 : ((1 : ℂ) : MyP.T) = 0 := h4
  exact one_ne_zero (h5 : (1 : ℂ) = 0)
