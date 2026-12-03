import OMAStatements.S_arxiv_2010_01906
import Mathlib

namespace LocalProof
open OMA.S_arxiv_2010_01906
lemma central {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (e : L ≃ₗ[K] M × W) (A : L)
    (D : Module.End K M) (T : Module.End K W)
    (h : ∀ x : L, e ⁅A, x⁆ = (D (e x).1, T (e x).2)) :
    centralizerInLevi e A ↔ IsUnit T := by
  have he : centralizerInLevi e A ↔ Function.Injective T := by
    constructor
    · intro hc u v huv
      have hw : T (u - v) = 0 := by simp [map_sub, huv]
      have hwzero : u - v = 0 := by
        have hz : ⁅A, e.symm (0,u - v)⁆ = 0 := by
          apply e.injective
          simp [h, hw]
        simpa using hc _ hz
      exact sub_eq_zero.mp hwzero
    · intro ht x hx
      apply ht
      have hh := congrArg Prod.snd (h x)
      simpa [hx] using hh.symm
  rw [he]
  rw [Module.End.isUnit_iff]
  exact ⟨fun hi => ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩, fun hb => hb.1⟩
lemma nil_inj {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (T U N : Module.End K W) (hc : Commute N T) (hn : IsNilpotent N)
    (hu : Function.Injective U)
    (hU : ∀ x, N x = 0 → T x = 0 → U x = 0) : Function.Injective T := by
  have hz : ∀ n : ℕ, ∀ x : W, (N ^ n) x = 0 → T x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx ht; simpa using hx
    | succ n ih =>
      intro x hx ht
      have hnt : T (N x) = 0 := by
        have he := congrArg (fun f : Module.End K W => f x) hc.eq
        simpa [Module.End.mul_apply, ht] using he.symm
      have hnx : N x = 0 := ih (N x) (by simpa [pow_succ, Module.End.mul_apply] using hx) hnt
      apply hu
      simpa using hU x hnx ht
  obtain ⟨n, hn⟩ := hn
  intro x y hxy
  have hzero := hz n (x-y) (by simp [hn]) (by simp [map_sub, hxy])
  exact sub_eq_zero.mp hzero
end LocalProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N h hss hc hn
  refine ⟨LocalProof.central e A D (S + N) h, ?_, (LocalProof.central e Ass Dss S hss).symm⟩
  have equiv (T : Module.End K W) : IsUnit T ↔ Function.Injective T := by
    rw [Module.End.isUnit_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩
  rw [equiv, equiv]
  constructor
  · intro hi
    apply LocalProof.nil_inj S (S+N) N hc hn hi
    intro x hnx hsx
    simp [hsx, hnx]
  · intro hi
    apply LocalProof.nil_inj (S+N) S N (hc.add_right (Commute.refl N)) hn hi
    intro x hnx hsum
    simpa [hnx] using hsum
