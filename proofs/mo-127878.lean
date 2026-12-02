import OMAStatements.S_mo_127878
import Mathlib

namespace OMA.P127878

variable {β : Type*}

def inv' (a : β × Bool) : β × Bool := (a.1, !a.2)

def R : List (β × Bool) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b ≠ inv' a ∧ R (b :: t)

lemma R_cons (a : β × Bool) (L : List (β × Bool)) :
    R (a :: L) ↔ R L ∧ ∀ b ∈ L.head?, b ≠ inv' a := by
  cases L with
  | nil => simp [R]
  | cons b t => simp [R, and_comm]

lemma not_R_append (x : β) (b : Bool) (L2 : List (β × Bool)) :
    ∀ L1 : List (β × Bool), ¬ R (L1 ++ (x, b) :: (x, !b) :: L2) := by
  intro L1
  induction L1 with
  | nil => simp [R, inv']
  | cons a t ih =>
    intro h
    rw [List.cons_append, R_cons] at h
    exact ih h.1

lemma exists_of_not_R : ∀ L : List (β × Bool), ¬ R L →
    ∃ L1 L2 x b, L = L1 ++ (x, b) :: (x, !b) :: L2 := by
  intro L
  induction L with
  | nil => intro h; exact absurd trivial h
  | cons a t ih =>
    intro h
    cases t with
    | nil => exact absurd trivial h
    | cons b t' =>
      simp only [R] at h
      by_cases hb : b = inv' a
      · refine ⟨[], t', a.1, a.2, ?_⟩
        subst hb
        rfl
      · have : ¬ R (b :: t') := fun h' => h ⟨hb, h'⟩
        obtain ⟨L1, L2, x, c, e⟩ := ih this
        exact ⟨a :: L1, L2, x, c, by rw [e]; rfl⟩

lemma R_reduce [DecidableEq β] (L : List (β × Bool)) : R (FreeGroup.reduce L) := by
  by_contra h
  obtain ⟨L1, L2, x, b, e⟩ := exists_of_not_R _ h
  exact FreeGroup.reduce.not e

lemma reduce_eq_of_R [DecidableEq β] (L : List (β × Bool)) (hR : R L) :
    FreeGroup.reduce L = L := by
  have h : FreeGroup.Red L (FreeGroup.reduce L) := FreeGroup.reduce.red
  rcases Relation.ReflTransGen.cases_head h with h1 | ⟨c, hs, _⟩
  · exact h1.symm
  · exfalso
    cases hs with
    | not => exact not_R_append _ _ _ _ hR

variable [Fintype β] [DecidableEq β]

def T : ℕ → β × Bool → Finset (List (β × Bool))
  | 0, a => {[a]}
  | n + 1, a => (Finset.univ.filter (fun b => b ≠ inv' a)).biUnion
      (fun b => (T n b).image (List.cons a))

lemma mem_T : ∀ (n : ℕ) (a : β × Bool) (L : List (β × Bool)),
    L ∈ T n a ↔ L.length = n + 1 ∧ L.head? = some a ∧ R L := by
  intro n
  induction n with
  | zero =>
    intro a L
    simp only [T, Finset.mem_singleton]
    constructor
    · rintro rfl; simp [R]
    · rintro ⟨hl, hh, -⟩
      cases L with
      | nil => simp at hl
      | cons x t =>
        simp at hl hh
        subst hl; subst hh; rfl
  | succ n ih =>
    intro a L
    simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, ih]
    constructor
    · rintro ⟨b, hb, t, ⟨hl, hh, hr⟩, rfl⟩
      refine ⟨by simp [hl], rfl, ?_⟩
      rw [R_cons]
      refine ⟨hr, ?_⟩
      intro c hc
      rw [hh] at hc
      simp at hc
      subst hc
      exact hb
    · rintro ⟨hl, hh, hr⟩
      cases L with
      | nil => simp at hh
      | cons x t =>
        simp at hh hl
        subst hh
        rw [R_cons] at hr
        obtain ⟨hr, hne⟩ := hr
        cases t with
        | nil => simp at hl
        | cons b t' =>
          exact ⟨b, hne b (by simp), b :: t', ⟨by simpa using hl, rfl, hr⟩, rfl⟩

lemma card_T : ∀ (n : ℕ) (a : β × Bool), (T n a).card = (Fintype.card (β × Bool) - 1) ^ n := by
  intro n
  induction n with
  | zero => intro a; simp [T]
  | succ n ih =>
    intro a
    rw [T, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun b _ => by
        rw [Finset.card_image_of_injective _ List.cons_injective, ih])]
      have hc : (Finset.univ.filter (fun b => b ≠ inv' a)).card
          = Fintype.card (β × Bool) - 1 := by
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [Finset.sum_const, smul_eq_mul, hc, pow_succ, mul_comm]
    · intro x _ y _ hxy
      refine Finset.disjoint_left.2 ?_
      intro L h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨t, ht, rfl⟩ := h1
      obtain ⟨t', ht', e⟩ := h2
      have e' : t' = t := List.cons_injective e
      rw [e'] at ht'
      have := ((mem_T n x t).1 ht).2.1
      have := ((mem_T n y t).1 ht').2.1
      apply hxy
      simp_all

lemma card_all (m : ℕ) : (Finset.univ.biUnion (T (β := β) m)).card
    = Fintype.card (β × Bool) * (Fintype.card (β × Bool) - 1) ^ m := by
  rw [Finset.card_biUnion]
  · simp [card_T]
  · intro x _ y _ hxy
    refine Finset.disjoint_left.2 ?_
    intro L h1 h2
    have := ((mem_T m x L).1 h1).2.1
    have := ((mem_T m y L).1 h2).2.1
    apply hxy
    simp_all

lemma mem_all (m : ℕ) (L : List (β × Bool)) :
    L ∈ Finset.univ.biUnion (T (β := β) m) ↔ L.length = m + 1 ∧ R L := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_T]
  constructor
  · rintro ⟨a, hl, -, hr⟩; exact ⟨hl, hr⟩
  · rintro ⟨hl, hr⟩
    cases L with
    | nil => simp at hl
    | cons x t => exact ⟨x, hl, rfl, hr⟩

end OMA.P127878

open OMA.P127878 in
theorem OMA.solution : type_of% @OMA.S_mo_127878.main := by
  intro k n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have himg : FreeGroup.toWord '' {g : FreeGroup (Fin k) | g.norm = m + 1}
      = ↑(Finset.univ.biUnion (T (β := Fin k) m)) := by
    ext L
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_coe, mem_all]
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨hg, ?_⟩
      rw [← FreeGroup.reduce_toWord]
      exact R_reduce _
    · rintro ⟨hl, hr⟩
      refine ⟨FreeGroup.mk L, ?_, ?_⟩
      · unfold FreeGroup.norm
        rw [FreeGroup.toWord_mk, reduce_eq_of_R _ hr, hl]
      · rw [FreeGroup.toWord_mk, reduce_eq_of_R _ hr]
  rw [← Set.ncard_image_of_injective _ FreeGroup.toWord_injective, himg,
    Set.ncard_coe_finset, card_all]
  have : Fintype.card (Fin k × Bool) = 2 * k := by simp [mul_comm]
  rw [this]
  simp
