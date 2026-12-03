import OMAStatements.S_mo_372120
import Mathlib

open Filter Set Topology

namespace OMA.MO372120Sol
open OMA.S_mo_372120

/-- Weak convergence to 0 in `WeakSpace` from convergence of every functional. -/
lemma weak_tendsto (g : ℕ → CInterval)
    (h : ∀ φ : Dual, Tendsto (fun n => φ (g n)) atTop (𝓝 0)) :
    Tendsto (fun n => toWeakSpace ℝ CInterval (g n)) atTop
      (𝓝 (toWeakSpace ℝ CInterval 0)) := by
  rw [show (𝓝 (toWeakSpace ℝ CInterval 0)) =
      comap (fun x (y : Dual) => (topDualPairing ℝ CInterval).flip x y) (𝓝 _) from
      nhds_induced _ _]
  refine Filter.tendsto_comap_iff.mpr ?_
  rw [tendsto_pi_nhds]
  intro y
  have := h y
  convert this using 2
  all_goals first | rfl | exact map_zero y

/-- A bounded sequence with pointwise at most one nonzero term is weakly null. -/
lemma weak_null (g : ℕ → CInterval) (hb : ∀ n x, |g n x| ≤ 1)
    (hd : ∀ n m x, n ≠ m → g n x ≠ 0 → g m x ≠ 0 → False) (φ : Dual) :
    Tendsto (fun n => φ (g n)) atTop (𝓝 0) := by
  classical
  set s : ℕ → ℝ := fun n => if 0 ≤ φ (g n) then 1 else -1 with hs
  have hs1 : ∀ n, |s n| ≤ 1 := by
    intro n
    show |(if 0 ≤ φ (g n) then (1:ℝ) else -1)| ≤ 1
    split_ifs <;> simp
  have hsabs : ∀ n, s n * φ (g n) = |φ (g n)| := by
    intro n
    show (if 0 ≤ φ (g n) then (1:ℝ) else -1) * φ (g n) = |φ (g n)|
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hsum : ∀ N, ∑ i ∈ Finset.range N, |φ (g i)| ≤ ‖φ‖ := by
    intro N
    set G : CInterval := ∑ i ∈ Finset.range N, s i • g i with hG
    have hGx : ∀ x, G x = ∑ i ∈ Finset.range N, s i * g i x := by
      intro x; simp [hG, ContinuousMap.coe_sum, Finset.sum_apply]
    have hGn : ‖G‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).mpr ?_
      intro x
      rw [Real.norm_eq_abs, hGx]
      by_cases hex : ∃ n ∈ Finset.range N, g n x ≠ 0
      · obtain ⟨n0, hn0, hne⟩ := hex
        rw [Finset.sum_eq_single_of_mem n0 hn0]
        · rw [abs_mul]
          exact mul_le_one₀ (hs1 n0) (abs_nonneg _) (hb n0 x)
        · intro m _ hm
          by_cases hz : g m x = 0
          · simp [hz]
          · exact (hd n0 m x (Ne.symm hm) hne hz).elim
      · push_neg at hex
        rw [Finset.sum_eq_zero (fun i hi => by simp [hex i hi])]
        simp
    have : ∑ i ∈ Finset.range N, |φ (g i)| = φ G := by
      rw [hG, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, hsabs]
    rw [this]
    calc φ G ≤ ‖φ G‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖G‖ := φ.le_opNorm G
      _ ≤ ‖φ‖ * 1 := by gcongr
      _ = ‖φ‖ := mul_one _
  have hsm : Summable (fun i => |φ (g i)|) :=
    summable_of_sum_range_le (fun _ => abs_nonneg _) hsum
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hsm.tendsto_atTop_zero

lemma arith1 (J Cp : ℝ) (hJ0 : 0 ≤ J) (hJ2 : J + 1 ≤ Cp) :
    1 ≤ 2 * (Cp + 2) ^ 2 * (1 / (J + 2) - 1 / (Cp + 3 / 2)) := by
  rw [div_sub_div _ _ (by linarith) (by linarith), mul_div_assoc',
    le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  have h1 : (J + 2) * (Cp + 3 / 2) ≤ (Cp + 2) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg (Cp + 2)) (by linarith : (0:ℝ) ≤ Cp - J - 1)]

lemma arith2 (J Cn Cp : ℝ) (hc0 : 0 ≤ Cn) (hJ1 : Cn ≤ J) (hJ2 : J + 1 ≤ Cp) :
    1 ≤ 2 * (Cp + 2) ^ 2 * (1 / (Cn + 3 / 2) - 1 / (J + 2)) := by
  rw [div_sub_div _ _ (by linarith) (by linarith), mul_div_assoc',
    le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  have h1 : (Cn + 3 / 2) * (J + 2) ≤ (Cp + 2) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg (Cp + 2)) (by linarith : (0:ℝ) ≤ J - Cn)]

end OMA.MO372120Sol

open OMA.S_mo_372120 OMA.MO372120Sol in
theorem OMA.solution : type_of% @OMA.S_mo_372120.main := by
  intro hK
  let t : ℕ → Interval := fun j => ⟨1 / ((j : ℝ) + 2), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]⟩
  have ht : Tendsto t atTop (𝓝 (⟨0, by simp⟩ : Interval)) := by
    rw [tendsto_subtype_rng]
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      have := this.comp (tendsto_add_atTop_nat 1)
      refine this.congr (fun j => ?_)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa [t] using h2
  obtain ⟨cut, weight, v, hmono, _hw0, hw1, hconv⟩ :=
    hK (fun j => ContinuousMap.evalCLM ℝ (t j)) (ContinuousMap.evalCLM ℝ ⟨0, by simp⟩)
      (fun f => by
        exact (f.continuous.tendsto _).comp ht)
  set C : ℕ → ℝ := fun n => (cut n : ℝ) with hC
  have hCm : ∀ n m, n ≤ m → C n ≤ C m := fun n m h => by
    exact (by exact_mod_cast hmono.monotone h : ((cut n : ℝ)) ≤ (cut m : ℝ))
  have hC0 : ∀ n, 0 ≤ C n := fun n => Nat.cast_nonneg (cut n)
  set a : ℕ → ℝ := fun n => 1 / (C (n + 1) + 3 / 2) with ha
  set b : ℕ → ℝ := fun n => 1 / (C n + 3 / 2) with hb
  set A : ℕ → ℝ := fun n => 2 * (C (n + 1) + 2) ^ 2 with hA
  have hApos : ∀ n, 0 < A n := fun n => by
    show 0 < 2 * (C (n+1) + 2) ^ 2
    have := hC0 (n+1); nlinarith [sq_nonneg (C (n+1) + 2)]
  let bump : ℕ → CInterval := fun n =>
    ⟨fun x => max 0 (min 1 (min (A n * ((x : ℝ) - a n)) (A n * (b n - (x : ℝ))))),
      by fun_prop⟩
  have hbv : ∀ n x, bump n x = max 0 (min 1 (min (A n * ((x : ℝ) - a n))
      (A n * (b n - (x : ℝ))))) := fun _ _ => rfl
  have h1 : ∀ n x, |bump n x| ≤ 1 := by
    intro n x
    rw [hbv, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have h2 : ∀ n x, bump n x ≠ 0 → a n < (x : ℝ) ∧ (x : ℝ) < b n := by
    intro n x h
    rw [hbv] at h
    constructor
    · by_contra hc
      push_neg at hc
      apply h
      apply max_eq_left
      have : A n * ((x : ℝ) - a n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hApos n).le (by linarith)
      exact (min_le_right _ _).trans ((min_le_left _ _).trans this)
    · by_contra hc
      push_neg at hc
      apply h
      apply max_eq_left
      have : A n * (b n - (x : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hApos n).le (by linarith)
      exact (min_le_right _ _).trans ((min_le_right _ _).trans this)
  have h3 : ∀ n m, n < m → b m ≤ a n := by
    intro n m hnm
    show 1 / (C m + 3 / 2) ≤ 1 / (C (n + 1) + 3 / 2)
    have := hCm (n + 1) m hnm
    have := hC0 (n + 1)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hd : ∀ n m x, n ≠ m → bump n x ≠ 0 → bump m x ≠ 0 → False := by
    intro n m x hnm hn hm
    have := h2 n x hn
    have := h2 m x hm
    rcases lt_or_gt_of_ne hnm with h | h
    · have := h3 n m h; linarith
    · have := h3 m n h; linarith
  have h4 : ∀ n, ∀ j ∈ Finset.Ico (cut n) (cut (n + 1)), bump n (t j) = 1 := by
    intro n j hj
    rw [Finset.mem_Ico] at hj
    have hJ1 : C n ≤ (j : ℝ) := (by exact_mod_cast hj.1 : ((cut n : ℝ)) ≤ (j : ℝ))
    have hJ2 : (j : ℝ) + 1 ≤ C (n + 1) :=
      (by exact_mod_cast hj.2 : (j : ℝ) + 1 ≤ (cut (n + 1) : ℝ))
    have hJ0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hc0 := hC0 n
    rw [hbv]
    have ht' : ((t j : Interval) : ℝ) = 1 / ((j : ℝ) + 2) := rfl
    rw [ht']
    have e1 : 1 ≤ A n * (1 / ((j : ℝ) + 2) - a n) := arith1 j (C (n+1)) hJ0 hJ2
    have e2 : 1 ≤ A n * (b n - 1 / ((j : ℝ) + 2)) := arith2 j (C n) (C (n+1)) hc0 hJ1 hJ2
    rw [min_eq_left (le_min e1 e2), max_eq_right zero_le_one]
  have hnull : ∀ φ : Dual, Tendsto (fun n => φ (bump n)) atTop (𝓝 0) :=
    weak_null bump h1 hd
  have hcpt : IsCompact (toWeakSpace ℝ CInterval '' (insert 0 (range bump))) := by
    rw [Set.image_insert_eq, ← Set.range_comp]
    exact (weak_tendsto bump hnull).isCompact_insert_range
  have hev := hconv _ hcpt (1 / 2) (by norm_num)
  have hev2 := (hnull v).eventually (Ioo_mem_nhds (show (-(1:ℝ)/2) < 0 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨n, hn1, hn2⟩ := (hev.and hev2).exists
  have := hn1 (bump n) (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  have hs : ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)),
      weight n j * (ContinuousMap.evalCLM ℝ (t j)) (bump n) = 1 := by
    rw [← hw1 n]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [ContinuousMap.evalCLM_apply, h4 n j hj, mul_one]
  rw [hs] at this
  rw [abs_lt] at this
  obtain ⟨l, r⟩ := hn2
  linarith [this.1, this.2]
