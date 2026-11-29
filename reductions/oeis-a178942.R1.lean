import OMAStatements.S_oeis_a178942
import Mathlib

namespace OMA.R_oeis_a178942_R1

open OMA.S_oeis_a178942

/-- For each n ≥ 2, primes q with denominator gap n / 2 occur above every bound. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, ∃ q : ℕ, q.Prime ∧ m < q ∧
  (((q : ℚ) - prevP q) / ((nextP q : ℚ) - q)).den = gap n / 2

/-- A nonempty set of primes has positive infimum. -/
def H2 : Prop := ∀ S : Set ℕ, S.Nonempty → (∀ x ∈ S, x.Prime) → 0 < sInf S

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178942.main := by
  intro h1 h2 n hn
  match n, hn with
  | 1, _ => simp [a]
  | k + 2, _ =>
    obtain ⟨q, hq, hmq, hden⟩ := h1 (k + 2) (by omega) (a (k + 1))
    rw [a]
    apply h2
    · exact ⟨q, hq, hmq, hden⟩
    · intro x hx
      exact hx.1

end OMA.R_oeis_a178942_R1
