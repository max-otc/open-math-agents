import OMAStatements.S_mo_302643
import Mathlib
open Polynomial
namespace Clearing
lemma coeff_scale {K : Type*} [Field K] (p : K[X]) (d : K) (n : ℕ) :
    (p.comp (C d * X)).coeff n = p.coeff n * d^n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k c =>
    simp only [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      C_mul_X_pow_eq_monomial, coeff_monomial]
    by_cases h : k = n
    · subst k; simp
    · simp [coeff_monomial, h, Ne.symm h]
end Clearing
 theorem OMA.solution : type_of% @OMA.S_mo_302643.main := by
  classical
  intro F A R K _ _ _ _ _ _ _ _ _ φ hadd hmul hF h0 h1
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := F) (A := A)
  let t : Finset K := s.biUnion fun a => (φ a).support.image (φ a).coeff
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) t id
  have hd : algebraMap R K (b : R) ≠ 0 := by
    intro h
    have hz : (b : R) = 0 := IsFractionRing.injective R K (h.trans (map_zero _).symm)
    exact nonZeroDivisors.ne_zero b.property hz
  let d : K := algebraMap R K (b : R)
  have hd' : d ≠ 0 := hd
  have gen : ∀ a ∈ s, ∃ P : R[X], (φ a).comp (C d * X) = C d * P.map (algebraMap R K) := by
    intro a ha
    have hc : ∀ n, ∃ r : R, algebraMap R K r * d = (φ a).coeff n * d^n := by
      intro n
      rcases n with _ | n
      · exact ⟨0, by simp [h0]⟩
      rcases n with _ | n
      · obtain ⟨r, hr⟩ := h1 a
        exact ⟨r, by simp [hr]⟩
      by_cases hn : n+2 ∈ (φ a).support
      · have hmem : (φ a).coeff (n+2) ∈ t := by
          exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨n+2, hn, rfl⟩⟩
        obtain ⟨r, hr⟩ := hb _ hmem
        refine ⟨r * (b : R)^n, ?_⟩
        have hr' : algebraMap R K r = d * (φ a).coeff (n+2) := by simpa [Algebra.smul_def, d] using hr
        simp only [map_mul, map_pow, hr']
        dsimp [d] at *
        ring
      · have hz : (φ a).coeff (n+2) = 0 := by simpa using hn
        exact ⟨0, by simp [hz]⟩
    choose c hc using hc
    refine ⟨∑ n ∈ (φ a).support, monomial n (c n), ?_⟩
    ext n
    rw [Clearing.coeff_scale, coeff_C_mul]
    simp only [Polynomial.coeff_map, Polynomial.finset_sum_coeff, coeff_monomial]
    by_cases hn : n ∈ (φ a).support
    · simp [hn, ← hc n, mul_comm]
    · have hz : (φ a).coeff n = 0 := by simpa using hn
      simp [hn, hz]
  refine ⟨d, hd', ?_⟩
  intro a
  have ha : a ∈ Algebra.adjoin F (↑s : Set A) := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact gen a ha
  | algebraMap c =>
    obtain ⟨r, hr⟩ := hF c
    refine ⟨C r * X, ?_⟩
    simp only [hr, mul_comp, C_comp, X_comp, Polynomial.map_mul, map_C, map_X]
    ring
  | add a b _ _ ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    refine ⟨P + Q, ?_⟩
    simp only [hadd, add_comp, hP, hQ, Polynomial.map_add, mul_add]
  | mul a b _ _ ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    refine ⟨P.comp Q, ?_⟩
    rw [hmul, comp_assoc, hQ]
    have he : C d * Q.map (algebraMap R K) = (C d * X).comp (Q.map (algebraMap R K)) := by
      simp
    rw [he, ← comp_assoc, hP, mul_comp, C_comp, Polynomial.map_comp]

