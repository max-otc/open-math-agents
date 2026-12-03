import OMAStatements.S_mo_289114
import Mathlib
open Finset
namespace CoverProof
lemma count {n : ℕ} (S : Finset (Finset (Fin n))) :
    (∑ i : Fin n, (S.filter (fun t => i ∈ t)).card) = ∑ t ∈ S, t.card := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  try simp
end CoverProof
 theorem OMA.solution : type_of% @OMA.S_mo_289114.main := by
  classical
  intro q T hT
  dsimp
  constructor
  · rintro ⟨C, hC, hc⟩
    have hcount := CoverProof.count C
    have hsize : C.card ≤ q := by
      have he : (∑ t ∈ C, t.card) = C.card * 3 := by
        calc
          _ = ∑ t ∈ C, 3 := sum_congr rfl (fun t ht => hT t (hC ht))
          _ = _ := by simp
      simp only [hc, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hcount
      omega
    refine ⟨C, fun t ht => mem_union_left _ (hC ht), hsize, fun _ => 1, ?_⟩
    intro i
    have := hc i
    have he : (∑ t ∈ C, if i ∈ t then (1 : ℤ) else 0) = (C.filter (fun t => i ∈ t)).card := by simp
    rw [he, this]
    rfl
  · rintro ⟨S, hS, hs, a, ha⟩
    have hcover : ∀ i : Fin (3*q), 1 ≤ (S.filter (fun t => i ∈ t)).card := by
      intro i
      by_contra h
      have hz : S.filter (fun t => i ∈ t) = ∅ := card_eq_zero.mp (by omega)
      have hn : ∀ t ∈ S, i ∉ t := by
        intro t ht hi
        have : t ∈ S.filter (fun t => i ∈ t) := mem_filter.mpr ⟨ht, hi⟩
        rw [hz] at this
        simpa using this
      have := ha i
      have he : (∑ t ∈ S, if i ∈ t then a t else 0) = 0 := by
        apply sum_eq_zero
        intro t ht
        rw [if_neg (hn t ht)]
      omega
    have hbound : ∀ t ∈ S, t.card ≤ 3 := by
      intro t ht
      rcases mem_union.mp (hS ht) with h | h
      · exact le_of_eq (hT t h)
      · rcases mem_image.mp h with ⟨i, _, rfl⟩
        try simp
    have hlow : 3*q ≤ ∑ t ∈ S, t.card := by
      rw [← CoverProof.count]
      simpa using sum_le_sum (s := (univ : Finset (Fin (3*q)))) (fun i _ => hcover i)
    have hupp : (∑ t ∈ S, t.card) ≤ S.card * 3 := by
      simpa using sum_le_sum hbound
    have htotal : (∑ t ∈ S, t.card) = S.card * 3 := by omega
    have hthree : ∀ t ∈ S, t.card = 3 := by
      have he : (∑ t ∈ S, t.card) = ∑ _t ∈ S, 3 := by simpa using htotal
      exact (sum_eq_sum_iff_of_le hbound).mp he
    refine ⟨S, ?_, ?_⟩
    · intro t ht
      rcases mem_union.mp (hS ht) with h | h
      · exact h
      · rcases mem_image.mp h with ⟨i, _, he⟩
        have := hthree t ht
        rw [← he] at this
        try simp at this
    · have he : (∑ i : Fin (3*q), 1) = ∑ i : Fin (3*q), (S.filter (fun t => i ∈ t)).card := by
        rw [CoverProof.count]
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      have hall := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ (univ : Finset (Fin (3*q)))) => hcover i)).mp he
      intro i
      exact (hall i (mem_univ i)).symm
