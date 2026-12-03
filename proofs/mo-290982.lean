import OMAStatements.S_mo_290982
import Mathlib

 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290982.main) := by
  intro h
  let H : AddSubgroup ℤ :=
    { carrier := {x | (2 : ℤ) ∣ x}
      zero_mem' := dvd_zero 2
      add_mem' := fun hx hy => dvd_add hx hy
      neg_mem' := fun hx => dvd_neg.mpr hx }
  have hone : (1 : ℤ) ∈ AddSubgroup.closure ((∅ : Set ℤ) ∪ {1}) :=
    AddSubgroup.subset_closure (by simp)
  have htwo : (2 : ℤ) ∈ AddSubgroup.closure ((∅ : Set ℤ) ∪ {1}) := by
    convert AddSubgroup.add_mem _ hone hone using 1 <;> norm_num
  have hn : (2 : ℤ) ∉ AddSubgroup.closure (∅ : Set ℤ) := by simp
  have hex := h.2 ∅ 1 2 htwo hn
  have hle : AddSubgroup.closure ((∅ : Set ℤ) ∪ {2}) ≤ H := by
    apply (AddSubgroup.closure_le _).2
    intro x hx
    simp only [Set.empty_union, Set.mem_singleton_iff] at hx
    subst x
    exact dvd_refl 2
  have hd : (2 : ℤ) ∣ 1 := hle hex
  norm_num at hd
