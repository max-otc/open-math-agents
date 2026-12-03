import OMAStatements.S_mo_303127
import Mathlib
namespace RepProof
open OMA.S_mo_303127
universe u
variable {K G V : Type u} [NontriviallyNormedField K] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V]
def forward (r : ClassicalRep K G V) : PointsRep K G V where
  act X _ g v := ⟨fun x => r.act (g x, v x), r.act.continuous.comp (g.continuous.prodMk v.continuous)⟩
  naturality := by intros; rfl
  unit_act := by intros; ext x; exact r.unit_act _
  mul_act := by intros; ext x; exact r.mul_act _ _ _
  add_act := by intros; ext x; exact r.add_act _ _ _
  scalar_act := by intros; ext x; exact r.scalar_act _ _ _
def recover (p : PointsRep K G V) : C(G × V, V) :=
  p.act (G × V) ⟨Prod.fst, continuous_fst⟩ ⟨Prod.snd, continuous_snd⟩
lemma evaluation (p : PointsRep K G V) {X : Type u} [TopologicalSpace X]
    (g : C(X,G)) (v : C(X,V)) (x : X) :
    p.act X g v x = recover p (g x,v x) := by
  have h := p.naturality (⟨fun x => (g x, v x), g.continuous.prodMk v.continuous⟩ : C(X,G × V))
    (⟨Prod.fst, continuous_fst⟩ : C(G × V,G)) (⟨Prod.snd, continuous_snd⟩ : C(G × V,V))
  exact (congrArg (fun f : C(X,V) => f x) h).symm

def backward (p : PointsRep K G V) : ClassicalRep K G V where
  act := recover p
  unit_act := by
    intro v
    have h := congrArg (fun f : C(V,V) => f 0) (p.unit_act V (ContinuousMap.const V v))
    simp only [evaluation] at h
    simpa using h
  mul_act := by
    intro g h v
    have e := congrArg (fun f : C(V,V) => f 0)
      (p.mul_act V (ContinuousMap.const V g) (ContinuousMap.const V h) (ContinuousMap.const V v))
    simp only [evaluation] at e
    simpa using e
  add_act := by
    intro g v w
    have e := congrArg (fun f : C(V,V) => f 0)
      (p.add_act V (ContinuousMap.const V g) (ContinuousMap.const V v) (ContinuousMap.const V w))
    simp only [ContinuousMap.add_apply, evaluation] at e
    simpa using e
  scalar_act := by
    intro g c v
    have e := congrArg (fun f : C(V,V) => f 0)
      (p.scalar_act V (ContinuousMap.const V g) (ContinuousMap.const V c) (ContinuousMap.const V v))
    simp only [scale, ContinuousMap.coe_mk, evaluation] at e
    simpa using e
end RepProof

theorem OMA.solution : type_of% @OMA.S_mo_303127.main := by
  intro K G V _ _ _ _ _ _ _
  refine ⟨{ toFun := RepProof.forward, invFun := RepProof.backward,
            left_inv := ?_, right_inv := ?_ }, ?_⟩
  · intro r
    have extC (a b : OMA.S_mo_303127.ClassicalRep K G V) (h : a.act = b.act) : a = b := by
      cases a; cases b; cases h; rfl
    apply extC
    rfl
  · intro p
    have extP (a b : OMA.S_mo_303127.PointsRep K G V) (h : a.act = b.act) : a = b := by
      cases a; cases b; cases h; rfl
    apply extP
    funext X t g v
    apply ContinuousMap.ext
    intro x
    exact (RepProof.evaluation p g v x).symm
  · intros; rfl
