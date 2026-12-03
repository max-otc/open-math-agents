import OMAStatements.S_mo_304096
import Mathlib

namespace Counterexample
open OMA.S_mo_304096

def Q : Set Pt := {p | p.1^2 + p.2.1^2 = p.2.2}
def H : Plane := ⟨0, 1, 0, 0, Or.inr (Or.inl one_ne_zero)⟩
def K : Plane := ⟨0, 1, 0, 1, Or.inr (Or.inl one_ne_zero)⟩
def u (t : ℝ) : Pt := (t, 0, t^2)
def v (t : ℝ) : Pt := (t, 1, t^2 + 1)
def plane (a b : ℝ) : Plane := ⟨a+b, 1, -1, a*b, Or.inr (Or.inl one_ne_zero)⟩
def xs : Fin 6 → ℝ := ![0,1,2,3,-2,4]
def ys : Fin 7 → ℝ := ![0,1,2,3,-2,4,0]
def A (i : Fin 6) := u (xs i)
def B (i : Fin 7) := v (ys i)
def P (i : Fin 6) := plane (xs i) (xs (i+1))

lemma quadric : Quadric Q := by
  refine ⟨AffineEquiv.refl ℝ Pt, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
  ext p
  all_goals simp [Q]

lemma cut (a b : ℝ) : (plane a b).carrier ∩ (Q ∩ K.carrier) = {v a, v b} := by
  ext p
  rcases p with ⟨x,y,z⟩
  change (((a+b)*x + 1*y + (-1)*z = a*b) ∧ (x^2+y^2=z) ∧
    (0*x+1*y+0*z=1)) ↔ ((x,y,z)=v a ∨ (x,y,z)=v b)
  constructor
  · rintro ⟨hp,hq,hk⟩
    have hy : y = 1 := by linarith
    subst y
    have hz : z = x^2 + 1 := by nlinarith [hq]
    have hf : (x-a)*(x-b)=0 := by nlinarith [hp, hq]
    rcases mul_eq_zero.mp hf with ha | hb
    · have hx : x=a := sub_eq_zero.mp ha
      subst x
      left
      all_goals simp [v, hz]
    · have hx : x=b := sub_eq_zero.mp hb
      subst x
      right
      all_goals simp [v, hz]
  · rintro (h | h) <;> cases h <;> norm_num <;> ring

lemma edge (a b : ℝ) (hab : a ≠ b) :
    u a ∈ (plane a b).carrier ∧ u b ∈ (plane a b).carrier ∧
    (∀ t : ℝ, v a ≠ u a + t • (u b - u a)) ∧ v a ≠ v b ∧
    (plane a b).carrier ∩ (Q ∩ K.carrier) = {v a, v b} := by
  refine ⟨?_, ?_, ?_, ?_, cut a b⟩
  · change (a+b)*a + 1*0 + (-1)*a^2 = a*b
    all_goals ring
  · change (a+b)*b + 1*0 + (-1)*b^2 = a*b
    all_goals ring
  · intro t he
    have he' := congrArg (fun p : Pt => p.2.1) he
    all_goals norm_num [u, v] at he'
  · intro he
    all_goals exact hab (congrArg Prod.fst he)

lemma line_excludes_empty (S : Set Pt) (h : Line S) : S.Nonempty := by
  rcases h with ⟨p,w,hw,rfl⟩
  all_goals exact ⟨p, 0, by simp⟩

lemma disjoint : (P 0).carrier ∩ (P 3).carrier = ∅ := by
  ext p
  rcases p with ⟨x,y,z⟩
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  change ¬ ((0+1)*x+1*y+(-1)*z=0*1 ∧ (3+(-2))*x+1*y+(-1)*z=3*(-2))
  rintro ⟨h,k⟩
  all_goals linarith

lemma hypotheses : Function.Injective A ∧
    (∀ i, A i ∈ Q ∩ H.carrier) ∧ (∀ j, B j ∈ Q ∩ K.carrier) ∧
    (∀ i : Fin 6, A i ∈ (P i).carrier ∧ A (i+1) ∈ (P i).carrier ∧
    (∀ t : ℝ, B i.castSucc ≠ A i + t • (A (i+1) - A i)) ∧
    B i.castSucc ≠ B i.succ ∧
    (P i).carrier ∩ (Q ∩ K.carrier) = {B i.castSucc, B i.succ}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hx := congrArg Prod.fst hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [A, u, xs] at hx
  · intro i
    change (xs i)^2 + 0^2 = (xs i)^2 ∧ 0*(xs i)+1*0+0*(xs i)^2=0
    constructor <;> ring
  · intro j
    change (ys j)^2 + 1^2 = (ys j)^2+1 ∧ 0*(ys j)+1*1+0*((ys j)^2+1)=1
    constructor <;> ring
  · intro i
    have h1 : ys i.castSucc = xs i := by fin_cases i <;> rfl
    have h2 : ys i.succ = xs (i+1) := by fin_cases i <;> rfl
    have hn : xs i ≠ xs (i+1) := by
      fin_cases i
      · change (0:ℝ) ≠ 1; norm_num
      · change (1:ℝ) ≠ 2; norm_num
      · change (2:ℝ) ≠ 3; norm_num
      · change (3:ℝ) ≠ -2; norm_num
      · change (-2:ℝ) ≠ 4; norm_num
      · change (4:ℝ) ≠ 0; norm_num
    simp only [A, B, P, h1, h2]
    all_goals exact edge _ _ hn
end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304096.main) := by
  intro h
  obtain ⟨ha,hA,hB,hP⟩ := Counterexample.hypotheses
  have result := h _ _ _ _ _ _ Counterexample.quadric ha hA hB hP
  have hl := result.2.1 (0 : Fin 3)
  have hn := Counterexample.line_excludes_empty _ hl
  change ((Counterexample.P 0).carrier ∩ (Counterexample.P 3).carrier).Nonempty at hn
  rw [Counterexample.disjoint] at hn
  all_goals exact Set.not_nonempty_empty hn
