import OMAStatements.S_mo_289246
import Mathlib

namespace Proof289246
open OMA.S_mo_289246
lemma labels {X : Type*} {k : ℕ} (l : X → Fin k) (w : Equiv.Perm X) :
    w ∈ flagGroup l ↔ ∀ x, l (w x) = l x := by
  constructor
  · intro h x
    exact le_antisymm ((h (l x) x).2 le_rfl) ((h (l (w x)) x).1 le_rfl)
  · intro h j x
    rw [h x]

lemma young (k : ℕ) (d : Fin k → ℕ) :
    Function.Injective (Equiv.Perm.sigmaCongrRightHom (fun i => Fin (d i))) ∧
    (Equiv.Perm.sigmaCongrRightHom (fun i => Fin (d i))).range =
      flagGroup (fun x : (Σ i, Fin (d i)) => x.1) := by
  classical
  constructor
  · intro a b hab
    funext i
    apply Equiv.ext
    intro x
    have hx := congrArg (fun e : Equiv.Perm (Σ i, Fin (d i)) => e ⟨i,x⟩) hab
    change (⟨i, a i x⟩ : Σ i, Fin (d i)) = ⟨i, b i x⟩ at hx
    exact eq_of_heq (Sigma.mk.inj_iff.mp hx).2
  · ext w
    constructor
    · rintro ⟨p, rfl⟩
      apply (labels _ _).2
      intro x
      rfl
    · intro hw
      have h := (labels _ _).1 hw
      let f (i : Fin k) (x : Fin (d i)) : Fin (d i) :=
        Fin.cast (congrArg d (h ⟨i,x⟩)) (w ⟨i,x⟩).2
      have hf (i : Fin k) (x : Fin (d i)) :
          (⟨i, f i x⟩ : Σ i, Fin (d i)) = w ⟨i,x⟩ := by
        have aux (i j : Fin k) (e : j = i) (y : Fin (d j)) :
            (⟨i, Fin.cast (congrArg d e) y⟩ : Σ i, Fin (d i)) = ⟨j,y⟩ := by
          subst i
          rfl
        exact aux i (w ⟨i,x⟩).1 (h ⟨i,x⟩) (w ⟨i,x⟩).2
      have hinj (i : Fin k) : Function.Injective (f i) := by
        intro x y he
        have hh : w ⟨i,x⟩ = w ⟨i,y⟩ := by rw [← hf, ← hf, he]
        have hh' := w.injective hh
        exact eq_of_heq (Sigma.mk.inj_iff.mp hh').2
      let p (i : Fin k) : Equiv.Perm (Fin (d i)) :=
        Equiv.ofBijective (f i) ((Finite.injective_iff_bijective).mp (hinj i))
      refine ⟨p, ?_⟩
      apply Equiv.ext
      rintro ⟨i,x⟩
      exact hf i x
end Proof289246

theorem OMA.solution : type_of% @OMA.S_mo_289246.main := by
  constructor
  · intro k hk d hd
    exact Proof289246.young k d
  · intro n hn
    have hb : OMA.S_mo_289246.borel n = ⊥ := by
      apply le_antisymm
      · intro w hw
        apply Subgroup.mem_bot.mpr
        apply Equiv.ext
        exact (Proof289246.labels id w).1 hw
      · exact bot_le
    refine ⟨hb, ?_, ?_⟩
    · intro w
      ext g
      simp [OMA.S_mo_289246.cell, hb]
    · ext g
      simp [OMA.S_mo_289246.cell, hb]
