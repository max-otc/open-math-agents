import OMAStatements.S_mo_115069
import Mathlib

namespace OMA.S_mo_115069.Sol

theorem key (α : Type) [DecidableEq α] (k : ℕ) (hk : 2 ≤ k) : ∀ (s : ℕ) (F : Finset (Finset α)),
    (∀ A ∈ F, A.card = s) → s.factorial * (k - 1) ^ s < F.card →
    ∃ S ⊆ F, S.card = k ∧ ∃ Y : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y := by
  intro s
  induction s with
  | zero =>
    intro F hF h
    exfalso
    have : F.card ≤ 1 := Finset.card_le_one.2 (fun a ha b hb => by
      rw [Finset.card_eq_zero.1 (hF a ha), Finset.card_eq_zero.1 (hF b hb)])
    simp at h
    omega
  | succ s ih =>
    intro F hF h
    classical
    by_cases hbig : ∃ D ⊆ F, (D : Set (Finset α)).PairwiseDisjoint id ∧ k ≤ D.card
    · obtain ⟨D, hD, hdis, hc⟩ := hbig
      obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hc
      refine ⟨S, hS.trans hD, hSc, ∅, ?_⟩
      intro A hA B hB hne
      exact Finset.disjoint_iff_inter_eq_empty.1 (hdis (hS hA) (hS hB) hne)
    · push_neg at hbig
      obtain ⟨D, hDm, hDmax⟩ : ∃ D : Finset (Finset α), D ∈ F.powerset.filter (fun D : Finset (Finset α) => (D : Set (Finset α)).PairwiseDisjoint id) ∧
          ∀ E : Finset (Finset α), E ∈ F.powerset.filter (fun D : Finset (Finset α) => (D : Set (Finset α)).PairwiseDisjoint id) → E.card ≤ D.card := by
        apply Finset.exists_max_image _ Finset.card
        refine ⟨∅, ?_⟩
        simp
      simp only [Finset.mem_filter, Finset.mem_powerset] at hDm hDmax
      have hDc : D.card < k := hbig D hDm.1 hDm.2
      have hUcard : (D.biUnion id).card ≤ (k - 1) * (s + 1) := by
        calc (D.biUnion id).card ≤ ∑ A ∈ D, (id A).card := Finset.card_biUnion_le
          _ = ∑ A ∈ D, (s + 1) := Finset.sum_congr rfl (fun A hA => hF A (hDm.1 hA))
          _ = D.card * (s + 1) := by simp
          _ ≤ (k - 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
      have hmeet : ∀ A ∈ F, ∃ x ∈ A, x ∈ D.biUnion id := by
        intro A hA
        by_contra hno
        push_neg at hno
        have hAD : A ∉ D := by
          intro hAD
          obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [hF A hA]; omega : 0 < A.card)
          exact hno x hx (Finset.mem_biUnion.2 ⟨A, hAD, hx⟩)
        have hmem := hDmax (insert A D) ⟨Finset.insert_subset hA hDm.1, by
          rw [Finset.coe_insert]
          refine hDm.2.insert ?_
          intro B hB _
          rw [Finset.disjoint_left]
          intro x hx hxB
          exact hno x hx (Finset.mem_biUnion.2 ⟨B, hB, hxB⟩)⟩
        rw [Finset.card_insert_of_notMem hAD] at hmem
        omega
      have hex : ∃ x ∈ D.biUnion id, s.factorial * (k - 1) ^ s < (F.filter (fun A => x ∈ A)).card := by
        by_contra hno
        push_neg at hno
        have h1 : F.card ≤ ∑ x ∈ D.biUnion id, (F.filter (fun A => x ∈ A)).card := by
          calc F.card ≤ ((D.biUnion id).biUnion fun x => F.filter (fun A => x ∈ A)).card :=
                Finset.card_le_card (fun A hA => by
                  obtain ⟨x, hx, hxU⟩ := hmeet A hA
                  exact Finset.mem_biUnion.2 ⟨x, hxU, Finset.mem_filter.2 ⟨hA, hx⟩⟩)
            _ ≤ _ := Finset.card_biUnion_le
        have h2 : ∑ x ∈ D.biUnion id, (F.filter (fun A => x ∈ A)).card
            ≤ (D.biUnion id).card * (s.factorial * (k - 1) ^ s) := by
          calc _ ≤ ∑ x ∈ D.biUnion id, s.factorial * (k - 1) ^ s := Finset.sum_le_sum hno
            _ = _ := by simp
        have h3 : (D.biUnion id).card * (s.factorial * (k - 1) ^ s)
            ≤ (k - 1) * (s + 1) * (s.factorial * (k - 1) ^ s) := Nat.mul_le_mul_right _ hUcard
        have h4 : (s + 1).factorial * (k - 1) ^ (s + 1) = (k - 1) * (s + 1) * (s.factorial * (k - 1) ^ s) := by
          rw [Nat.factorial_succ, pow_succ]; ring
        rw [h4] at h
        omega
      obtain ⟨x, -, hx⟩ := hex
      have hinj : Set.InjOn (fun A : Finset α => A.erase x) (F.filter (fun A => x ∈ A) : Finset (Finset α)) := by
        intro A hA B hB hAB
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA hB
        have := congrArg (insert x) hAB
        simpa [Finset.insert_erase hA.2, Finset.insert_erase hB.2] using this
      obtain ⟨S', hS', hS'c, Y', hY'⟩ := ih ((F.filter (fun A => x ∈ A)).image (fun A => A.erase x))
        (by
          intro B hB
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
          rw [Finset.mem_filter] at hA
          rw [Finset.card_erase_of_mem hA.2, hF A hA.1]; rfl)
        (by rw [Finset.card_image_of_injOn hinj]; exact hx)
      have hnx : ∀ B ∈ S', x ∉ B := by
        intro B hB
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.1 (hS' hB)
        simp
      have hinj2 : Set.InjOn (insert x) (S' : Set (Finset α)) := by
        intro A hA B hB hAB
        have := congrArg (fun C => C.erase x) hAB
        simpa [Finset.erase_insert (hnx A hA), Finset.erase_insert (hnx B hB)] using this
      refine ⟨S'.image (insert x), ?_, ?_, insert x Y', ?_⟩
      · intro C hC
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hC
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 (hS' hB)
        rw [Finset.mem_filter] at hA
        rw [Finset.insert_erase hA.2]; exact hA.1
      · rw [Finset.card_image_of_injOn hinj2, hS'c]
      · intro C hC D' hD hne
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hC
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hD
        have hAB : A ≠ B := fun e => hne (by rw [e])
        have := hY' A hA B hB hAB
        rw [← this]
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        tauto

end OMA.S_mo_115069.Sol

theorem OMA.solution : type_of% @OMA.S_mo_115069.main := by
  intro α _ s k F hF h
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · exact ⟨∅, Finset.empty_subset _, by simp, ∅, by simp⟩
    · obtain ⟨A, hA⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt h)
      refine ⟨{A}, by simpa using hA, by simp, A, ?_⟩
      intro X hX Y hY hne
      simp at hX hY
      exact absurd (hX.trans hY.symm) hne
  · exact OMA.S_mo_115069.Sol.key α k hk s F hF h
