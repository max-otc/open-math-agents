import Mathlib

namespace OMA.S_arxiv_1907_09338

universe u v

variable {V : Type u} {E : Type v}

def Respects (a b : E → V) (c : V → Bool) (t : Set E) : Prop :=
  ∀ e ∈ t, c (a e) = c (b e)

def SpanningTree (a b : E → V) (t : Set E) : Prop :=
  Nonempty V ∧
  (∀ c : V → Bool, Respects a b c t → ∀ x y, c x = c y) ∧
  ∀ F : Finset E, F.Nonempty → (↑F : Set E) ⊆ t →
    ∃ e ∈ F, ∃ c : V → Bool, c (a e) ≠ c (b e) ∧
      ∀ f ∈ F, f ≠ e → c (a f) = c (b f)

def DisjointTrees {k : ℕ} (T : Fin k → Set E) : Prop :=
  ∀ i j, i ≠ j → ∀ e ∈ T i, e ∉ T j

def Covers {k : ℕ} (T : Fin k → Set E) : Prop :=
  ∀ e, ∃ i, e ∈ T i

theorem main : ∀ (V : Type u) (E : Type v) (a b : E → V), (∀ e, a e ≠ b e) →
    ∀ k : ℕ,
    (∃ T : Fin k → Set E, (∀ i, SpanningTree a b (T i)) ∧ DisjointTrees T ∧ Covers T) ↔
    (∃ P : Fin k → Set E, (∀ i, SpanningTree a b (P i)) ∧ DisjointTrees P) ∧
    (∃ R : Fin k → Set E, (∀ i, SpanningTree a b (R i)) ∧ Covers R) := by sorry

end OMA.S_arxiv_1907_09338
