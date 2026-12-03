import OMAStatements.S_arxiv_2106_00618
import Mathlib
open Set Filter Topology
namespace Work
lemma basic_open (A : Set ℕ) : IsOpen {u : Ultrafilter ℕ | A ∈ u} := by
  first
  | exact Ultrafilter.isOpen_basic A
  | exact Ultrafilter.isOpen_basic
  | exact (Ultrafilter.isClopen_basic A).isOpen
  | exact Ultrafilter.isClopen_basic.isOpen
  | exact (Ultrafilter.isClopen_setOf_mem A).isOpen
  | exact Ultrafilter.isClopen_setOf_mem.isOpen
  | exact Ultrafilter.isOpen_setOf_mem A
  | exact Ultrafilter.isOpen_setOf_mem
  | exact Ultrafilter.isOpen_setOf_mem (isOpen_discrete A)
  | exact isOpen_generateFrom_of_mem ⟨A, rfl⟩
  | exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨A, rfl⟩
  | change IsOpen (Ultrafilter.basic A); exact?
  | change IsOpen (Ultrafilter.Basic A); exact?
  | solve | aesop
lemma basis (u : Ultrafilter ℕ) : (𝓝 u).HasBasis (fun A : Set ℕ => A ∈ u) (fun A => {v : Ultrafilter ℕ | A ∈ v}) := by
  constructor
  intro N
  constructor
  · intro hN
    obtain ⟨O, hON, hO, hu⟩ := mem_nhds_iff.mp hN
    have key : ∀ O : Set (Ultrafilter ℕ), IsOpen O → ∀ u ∈ O,
        ∃ A : Set ℕ, A ∈ u ∧ {v : Ultrafilter ℕ | A ∈ v} ⊆ O := by
      intro O hO
      change TopologicalSpace.GenerateOpen (Set.range (fun A : Set ℕ => {v : Ultrafilter ℕ | A ∈ v})) O at hO
      induction hO with
      | basic O hO =>
        obtain ⟨A, rfl⟩ := hO
        exact fun u hu => ⟨A, hu, Subset.rfl⟩
      | univ =>
        exact fun u _ => ⟨Set.univ, Filter.univ_mem, Set.subset_univ _⟩
      | inter O P hO hP ihO ihP =>
        intro u hu
        obtain ⟨A, ha, hA⟩ := ihO u hu.1
        obtain ⟨B, hb, hB⟩ := ihP u hu.2
        refine ⟨A ∩ B, Filter.inter_mem ha hb, ?_⟩
        intro v hv
        exact ⟨hA (Filter.mem_of_superset hv Set.inter_subset_left), hB (Filter.mem_of_superset hv Set.inter_subset_right)⟩
      | sUnion K hK ih =>
        intro u hu
        obtain ⟨O, hOK, huO⟩ := Set.mem_sUnion.mp hu
        obtain ⟨A, ha, hA⟩ := ih O hOK u huO
        exact ⟨A, ha, hA.trans (Set.subset_sUnion_of_mem hOK)⟩
    obtain ⟨A, ha, hA⟩ := key O hO u hu
    exact ⟨A, ha, hA.trans hON⟩
  · rintro ⟨A, ha, hA⟩
    exact Filter.mem_of_superset ((basic_open A).mem_nhds ha) hA
open OMA.S_arxiv_2106_00618
lemma isolated (S : Set FreeUltrafilter) [DiscreteTopology S] (u : S) :
    ∃ A : Set ℕ, A ∈ u.val.val ∧ ∀ v : S, A ∈ v.val.val → v = u := by
  have hb : (𝓝 u).HasBasis (fun A : Set ℕ => A ∈ u.val.val)
      (fun A => {v : S | A ∈ v.val.val}) := by
    rw [nhds_subtype_eq_comap, nhds_subtype_eq_comap]
    exact ((Work.basis u.val.val).comap (fun v : FreeUltrafilter => v.val)).comap (fun v : S => v.val)
  obtain ⟨A, hA, hsub⟩ := hb.mem_iff.mp (show ({u} : Set S) ∈ 𝓝 u from IsOpen.mem_nhds (isOpen_discrete _) (by simp))
  exact ⟨A, hA, fun v hv => hsub hv⟩

lemma construct {I : Type*} [Encodable I] (f : I → Ultrafilter ℕ)
    (A : I → Set ℕ) (ha : ∀ u, A u ∈ f u)
    (hi : ∀ u v, A u ∈ f v → v = u) :
    ∃ B : I → Set ℕ, (∀ u, B u ∈ f u) ∧ Pairwise (fun u v => Disjoint (B u) (B v)) := by
  classical
  have hf (u : I) : {v : I | Encodable.encode v < Encodable.encode u}.Finite := by
    exact (Set.finite_Iio (Encodable.encode u)).preimage Encodable.encode_injective.injOn
  let t (u : I) := (hf u).toFinset
  have ht (u v : I) : v ∈ t u ↔ Encodable.encode v < Encodable.encode u := by simp [t]
  have hc (u : I) (s : Finset I) (hs : ∀ v ∈ s, v ≠ u) :
      (⋃ v ∈ s, A v)ᶜ ∈ f u := by
    induction s using Finset.induction_on with
    | empty =>
      have he : (⋃ v ∈ (∅ : Finset I), A v)ᶜ = Set.univ := by simp
      rw [he]
      exact Filter.univ_mem
    | @insert v s hv ih =>
      have hvu := hs v (by simp)
      have hnot : A v ∉ f u := fun h => hvu (hi v u h).symm
      have hv' : (A v)ᶜ ∈ f u := (f u).compl_mem_iff_notMem.mpr hnot
      have hs' := ih (fun w hw => hs w (by simp [hw]))
      filter_upwards [hv', hs'] with n hn hm
      simpa only [Finset.set_biUnion_insert, Set.compl_union, Set.mem_inter_iff] using And.intro hn hm
  refine ⟨fun u => A u ∩ (⋃ v ∈ t u, A v)ᶜ, ?_, ?_⟩
  · intro u
    exact Filter.inter_mem (ha u) (hc u (t u) (fun v hv he => by subst v; have := (ht u u).mp hv; omega))
  · intro u v hne
    apply Set.disjoint_left.mpr
    intro n hn hm
    have he : Encodable.encode u ≠ Encodable.encode v := fun h => hne (Encodable.encode_injective h)
    rcases lt_or_gt_of_ne he with h | h
    · exact hm.2 (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨(ht v u).mpr h, hn.1⟩⟩)
    · exact hn.2 (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨(ht u v).mpr h, hm.1⟩⟩)
end Work

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main := by
  classical
  intro S hS
  constructor
  · rintro ⟨A, ha, hd⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro u
    have ho : IsOpen {v : S | A u ∈ v.val.val} :=
      (Work.basic_open (A u)).preimage (continuous_subtype_val.comp continuous_subtype_val)
    have he : {v : S | A u ∈ v.val.val} = {u} := by
      ext v
      constructor
      · intro hv
        change v = u
        by_contra hne
        have hb := Filter.inter_mem hv (ha v)
        have hempty := Set.disjoint_iff_inter_eq_empty.mp (hd (fun huv : u = v => hne huv.symm))
        rw [hempty] at hb
        exact (Filter.empty_notMem (v.val.val : Filter ℕ)) hb
      · intro hv
        change v = u at hv
        rw [hv]
        exact ha u
    rw [← he]
    exact ho
  · intro h
    letI : DiscreteTopology S := h
    letI : Encodable S := hS.toEncodable
    choose A ha hi using Work.isolated S
    exact Work.construct (fun u : S => u.val.val) A ha hi
