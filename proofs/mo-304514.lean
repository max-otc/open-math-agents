import OMAStatements.S_mo_304514
import Mathlib
open OMA.S_mo_304514
open scoped BigOperators
namespace LocalProof
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
lemma fiber (q : I → J) (v : I → ℂ) (h : invariantCartan q v) (i : I) :
    orbitCartan q v (q i) = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * v i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases he : q k = q i
  · simp [he, h k i he]
  · simp [he]
lemma nz (q : I → J) (sur : Function.Surjective q) (j : J) :
    (∑ k : I, if q k = j then (1 : ℂ) else 0) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := sur j
  have hp : 0 < (Finset.univ.filter (fun k => q k = j)).card :=
    Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  simpa [Finset.sum_ite, Finset.filter_not, Finset.sum_const] using
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp) : ((Finset.univ.filter (fun k => q k = j)).card : ℂ) ≠ 0)
lemma pairing (q : I → J) (b : J → ℂ) (v : I → ℂ) :
    evalWeight (b ∘ q) v = evalWeight b (orbitCartan q v) := by
  unfold evalWeight orbitCartan
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp
lemma indicator (q : I → J) (a : I → ℂ) (j : J) :
    evalWeight a (fun i => if q i = j then 1 else 0) = orbitCartan q a j := by
  unfold evalWeight orbitCartan
  apply Finset.sum_congr rfl
  intro i hi
  split <;> simp_all
end LocalProof

theorem OMA.solution : type_of% @OMA.S_mo_304514.main := by
  classical
  intro I J _ _ _ q sur
  have inv (b : J → ℂ) : invariantCartan q (b ∘ q) := by
    intro i k h
    simp [Function.comp_def, h]
  have inj (v u : I → ℂ) (hv : invariantCartan q v) (hu : invariantCartan q u)
      (he : orbitCartan q v = orbitCartan q u) : v = u := by
    funext i
    have hh := congrFun he (q i)
    rw [LocalProof.fiber q v hv, LocalProof.fiber q u hu] at hh
    exact mul_left_cancel₀ (LocalProof.nz q sur (q i)) hh
  refine ⟨LocalProof.fiber q, ?_, ?_, ?_, ?_⟩
  · intro w
    let v : I → ℂ := fun i => w (q i) / (∑ k : I, if q k = q i then (1 : ℂ) else 0)
    have hv : invariantCartan q v := by
      intro i k h
      simp [v, h]
    have he : orbitCartan q v = w := by
      funext j
      obtain ⟨i, rfl⟩ := sur j
      rw [LocalProof.fiber q v hv]
      dsimp [v]
      exact mul_div_cancel₀ _ (LocalProof.nz q sur (q i))
    exact ⟨v, ⟨hv, he⟩, fun u hu => inj u v hu.1 hv (hu.2.trans he.symm)⟩
  · intro b d
    refine ⟨b ∘ q, ⟨inv b, ?_⟩, ?_⟩
    · intro v hv t
      rw [LocalProof.pairing]
    · intro a ha
      apply inj a (b ∘ q) ha.1 (inv b)
      funext j
      have hv : invariantCartan q (fun i => if q i = j then (1 : ℂ) else 0) := by
        intro i k h
        simp [h]
      have hh := ha.2 _ hv 0
      simp only [mul_zero, add_zero] at hh
      rw [← LocalProof.pairing] at hh
      simpa only [LocalProof.indicator] using hh
  · intro b
    constructor
    · intro h j
      obtain ⟨i, rfl⟩ := sur j
      exact h i
    · intro h i
      exact h (q i)
  · intro a ha
    constructor
    · intro hv
      let b : J → ℂ := fun j => a (Classical.choose (sur j))
      have he : a = b ∘ q := by
        funext i
        apply hv
        exact (Classical.choose_spec (sur (q i))).symm
      refine ⟨b, ⟨fun j => ha _, he⟩, ?_⟩
      intro c hc
      funext j
      obtain ⟨i, rfl⟩ := sur j
      exact (congrFun hc.2 i).symm.trans (congrFun he i)
    · rintro ⟨b, ⟨hb, rfl⟩, hu⟩
      exact inv b
