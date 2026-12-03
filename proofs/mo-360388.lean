import OMAStatements.S_mo_360388
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360388.main := by
  intro p hp hp2
  haveI := Fact.mk hp
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen ((p - 1) / 2)
  have h2 : 2 * ((p - 1) / 2) = p - 1 := by
    have := hp.odd_of_ne_two (by omega); obtain ⟨r, hr⟩ := this; omega
  rw [h2] at hm
  set x := bernoulli (p - 1) with hx
  set s := (Finset.range (p - 1 + 2)).filter (fun q => Nat.Prime q ∧ q - 1 ∣ p - 1)
  have hps : p ∈ s := by simp [s, hp]; omega
  have hden : p ∣ x.den := by
    by_contra hnd
    have hxn : padicNorm p x ≤ 1 := by
      rw [← Rat.num_div_den x, padicNorm.div]
      rw [(padicNorm.nat_eq_one_iff (p := p) x.den).2 hnd, div_one]
      exact padicNorm.of_int _
    have hT : padicNorm p (∑ q ∈ s.erase p, (1 : ℚ) / q) ≤ 1 := by
      apply padicNorm.sum_le' _ zero_le_one
      intro q hq
      rw [Finset.mem_erase] at hq
      have hq2 := (Finset.mem_filter.1 hq.2).2.1
      rw [padicNorm.div, padicNorm.one]
      have : ¬ p ∣ q := by
        intro h
        exact hq.1 ((Nat.prime_dvd_prime_iff_eq hp hq2).1 h).symm
      rw [(padicNorm.nat_eq_one_iff (p := p) q).2 this]; norm_num
    have hsplit : (1 : ℚ) / p = (m : ℚ) - x - ∑ q ∈ s.erase p, (1 : ℚ) / q := by
      rw [hm, ← Finset.add_sum_erase s _ hps]; ring
    have hle : padicNorm p ((1 : ℚ) / p) ≤ 1 := by
      rw [hsplit]
      refine le_trans (padicNorm.sub) (max_le ?_ hT)
      refine le_trans (padicNorm.sub) (max_le (padicNorm.of_int _) hxn)
    rw [padicNorm.div, padicNorm.one, padicNorm.padicNorm_p_of_prime] at hle
    have : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    rw [one_div, inv_inv] at hle
    linarith
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_mo_360388.coeff, if_pos rfl]
    intro h
    have hc := x.reduced
    have h1 : p ∣ x.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 h; simpa using this
    have := Nat.Coprime.coprime_dvd_left h1 hc
    have := Nat.Coprime.coprime_dvd_right hden this
    exact hp.one_lt.ne' ((Nat.coprime_self p).1 this)
  · intro n hn
    simp only [OMA.S_mo_360388.coeff, if_neg (show n ≠ 0 by omega)]
    apply Dvd.dvd.neg_right
    apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_left
    exact_mod_cast hden
