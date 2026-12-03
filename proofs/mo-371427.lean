import OMAStatements.S_mo_371427
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_371427.main := by
  constructor
  · intro D1 D2 h
    apply MvPolynomial.derivation_ext
    intro i
    exact congrFun h i
  · intro f
    exact ⟨MvPolynomial.mkDerivation ℚ f, by
      funext k; simp [MvPolynomial.mkDerivation_X]⟩
