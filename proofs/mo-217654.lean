import OMAStatements.S_mo_217654
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_217654.main := by
  intro n hn N k
  have hN : N = 2^n*4 := by simp only [N]; ring
  have h2 : 1 ≤ 2^n := Nat.one_le_two_pow
  have h8 : 2 ≤ 2^n := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hn
  have hk1 : 3^k ≤ N-1 := Nat.pow_log_le_self 3 (by omega)
  have hk2 : N-1 < 3^(k+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [pow_succ] at hk2
  have hk3 : 2^n < 3^k := by omega
  refine ⟨?_, by omega, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk3; simp at hk3 <;> omega
    · exact h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨_, h0, h1, h3⟩
    have hp' := Finset.mem_range.mp hp
    simp only [OMA.S_mo_217654.digit] at h0 h1 h3
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
    have hq : p / 2^n < 4 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    have : p / 2^n = 0 := by generalize p / 2^n = q at *; omega
    have hp2 : p < 2^n := by
      rwa [Nat.div_eq_zero_iff_lt (by positivity)] at this
    have : p / 3^k = 0 := Nat.div_eq_of_lt (by omega)
    rw [this] at h3; simp at h3
