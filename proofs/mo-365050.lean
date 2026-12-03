import OMAStatements.S_mo_365050
import Mathlib

open scoped BigOperators
open Filter

namespace OMA.Dis365050
open OMA.S_mo_365050

lemma wpos {n : ℕ} (w : Fin n → Bool) (k : ℕ) : 0 < wealth (1/4 : ℝ) 5 w k := by
  unfold wealth
  apply Finset.prod_pos
  intro i _
  split_ifs <;> norm_num

lemma wsucc {n : ℕ} (w : Fin n → Bool) (k : ℕ) :
    wealth (1/4 : ℝ) 5 w (k+1) ≤ wealth (1/4 : ℝ) 5 w k * 5 := by
  unfold wealth
  rw [Finset.prod_range_succ]
  have h0 : 0 ≤ ∏ i ∈ Finset.range k, (if h : i < n then (if w ⟨i, h⟩ then (1/4:ℝ) else 5) else 1) := by
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> norm_num
  apply mul_le_mul_of_nonneg_left _ h0
  split_ifs <;> norm_num

lemma term_le (n : ℕ) (w : Fin n → Bool) :
    wealth (1/4 : ℝ) 5 w n / (∑ k ∈ Finset.range n, wealth (1/4 : ℝ) 5 w k) ^ 2 ≤ 5 := by
  rcases n with _ | m
  · simp
  · have hS1 : wealth (1/4 : ℝ) 5 w m ≤ ∑ k ∈ Finset.range (m+1), wealth (1/4 : ℝ) 5 w k :=
      Finset.single_le_sum (f := fun k => wealth (1/4 : ℝ) 5 w k)
        (fun k _ => (wpos w k).le) (Finset.mem_range.2 (by omega))
    have hS2 : wealth (1/4 : ℝ) 5 w 0 ≤ ∑ k ∈ Finset.range (m+1), wealth (1/4 : ℝ) 5 w k :=
      Finset.single_le_sum (f := fun k => wealth (1/4 : ℝ) 5 w k)
        (fun k _ => (wpos w k).le) (Finset.mem_range.2 (by omega))
    have h0 : wealth (1/4 : ℝ) 5 w 0 = 1 := by simp [wealth]
    rw [h0] at hS2
    have hm := wpos w m
    have hs := wsucc w m
    have hSpos : 0 < (∑ k ∈ Finset.range (m+1), wealth (1/4 : ℝ) 5 w k) ^ 2 := by positivity
    rw [div_le_iff₀ hSpos]
    nlinarith

lemma Q_le (n : ℕ) : quotientExpectation (1/4 : ℝ) 5 n ≤ 5 := by
  unfold quotientExpectation
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ w : Fin n → Bool, (5:ℝ) := Finset.sum_le_sum (fun w _ => term_le n w)
    _ = 5 * 2 ^ n := by simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]; ring

lemma Q_nonneg (n : ℕ) : 0 ≤ quotientExpectation (1/4 : ℝ) 5 n := by
  unfold quotientExpectation
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro w _
  exact div_nonneg (wpos w n).le (by positivity)

lemma G_ge (n : ℕ) : (2:ℝ) ^ n ≤ guessedNormalizer (1/4 : ℝ) 5 n := by
  unfold guessedNormalizer
  rw [le_div_iff₀ (by positivity)]
  have hw : wealth (1/4 : ℝ) 5 (fun _ : Fin n => true) n = (1/4) ^ n := by
    unfold wealth
    rw [Finset.prod_congr rfl (g := fun _ => (1/4:ℝ))]
    · simp
    intro i hi
    rw [dif_pos (Finset.mem_range.1 hi)]; simp
  have := Finset.single_le_sum (f := fun w : Fin n → Bool => 1 / wealth (1/4 : ℝ) 5 w n)
    (fun w _ => (div_pos one_pos (wpos w n)).le) (Finset.mem_univ (fun _ : Fin n => true))
  beta_reduce at this
  rw [hw] at this
  calc (2:ℝ) ^ n * 2 ^ n = 1 / (1/4) ^ n := by
        rw [← mul_pow, one_div_pow, one_div_one_div]; norm_num
    _ ≤ _ := this

end OMA.Dis365050

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365050.main) := by
  intro h
  obtain ⟨c, hc, ht⟩ := h (1/4) 5 (by norm_num) (by norm_num) (by norm_num)
  have h0 : Tendsto (fun n : ℕ => OMA.S_mo_365050.quotientExpectation (1/4 : ℝ) 5 n /
      OMA.S_mo_365050.guessedNormalizer (1/4 : ℝ) 5 n) atTop (nhds 0) := by
    have hlim : Tendsto (fun n : ℕ => (5:ℝ) * (1/2) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (5:ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro n
      exact div_nonneg (OMA.Dis365050.Q_nonneg n)
        ((by positivity : (0:ℝ) ≤ 2 ^ n).trans (OMA.Dis365050.G_ge n))
    · intro n
      have hG := OMA.Dis365050.G_ge n
      have h2 : (0:ℝ) < 2 ^ n := by positivity
      rw [div_le_iff₀ (h2.trans_le hG)]
      have : (5:ℝ) * (1/2) ^ n * 2 ^ n = 5 := by
        rw [mul_assoc, ← mul_pow]; norm_num
      nlinarith [OMA.Dis365050.Q_le n, mul_le_mul_of_nonneg_left hG
        (by positivity : (0:ℝ) ≤ 5 * (1/2) ^ n)]
  have := tendsto_nhds_unique ht h0
  linarith
