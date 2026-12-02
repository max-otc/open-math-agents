import OMAStatements.S_mo_16533
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16533.main) := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hd, hz, hc⟩ := hN (max N 1) (le_max_left _ _)
  have h1 : p.natDegree = max N 1 :=
    le_antisymm hd (Polynomial.le_natDegree_of_ne_zero hc)
  have hpos : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree (fun h => by simp [h] at hc), h1]
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  obtain ⟨z, hz'⟩ := Complex.exists_root hpos
  exact hz z hz'
