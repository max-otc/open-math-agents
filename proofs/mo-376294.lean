import OMAStatements.S_mo_376294
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376294.main := by
  intro L M _ _ f br h1 h2 h3 h4
  have hB : ∀ p m k : M, br (p*m) k = br p (m*k*m⁻¹) * br m k := by
    intro p m k
    have := h4 m (m⁻¹*(p*m)) k
    rwa [show m*(m⁻¹*(p*m)) = p*m by group, mul_inv_cancel_right] at this
  have hE : ∀ k p m : M, br k (p*m) = br k m * br (m*k*m⁻¹) p := by
    intro k p m
    rw [h3 (p*m) k, hB p m k, mul_inv_rev, h3 k m, inv_inv, h3 p (m*k*m⁻¹)]
  have hfeq : ∀ (m : M) (l : L), f (br m (f l) * l) = m * f l * m⁻¹ := by
    intro m l; rw [map_mul, h1]; group
  have hF : ∀ (m : M) (l l' : L), br (f l * m * (f l)⁻¹) (f l * f l' * (f l)⁻¹)
      = l * br m (f l') * l⁻¹ := by
    intro m l l'
    have hk : f l * f l' * (f l)⁻¹ = f (l*l'*l⁻¹) := by simp [map_mul, map_inv]
    have hz : m * f l' * m⁻¹ = f (br m (f l') * l') := by rw [hfeq]
    have e1 := hB (f l * m) (f l)⁻¹ (f l * f l' * (f l)⁻¹)
    have e2 := hB (f l) m (f l')
    have e3 : (f l)⁻¹ * (f l * f l' * (f l)⁻¹) * ((f l)⁻¹)⁻¹ = f l' := by group
    have e4 : br (f l)⁻¹ (f l * f l' * (f l)⁻¹)
        = l⁻¹ * (l*l'*l⁻¹) * l⁻¹⁻¹ * (l*l'*l⁻¹)⁻¹ := by
      rw [hk, ← map_inv, h2]
    rw [e1, e3, e2, hz, h2, e4]; group
  have hmul : ∀ (m : M) (l l' : L), br m (f (l*l')) * (l*l')
      = (br m (f l) * l) * (br m (f l') * l') := by
    intro m l l'
    have e : f l * f l' = (f l * f l' * (f l)⁻¹) * f l := by group
    rw [map_mul, e, hE, hF]; group
  have hcomp : ∀ (m m' : M) (l : L), br (m*m') (f l) * l
      = br m (f (br m' (f l) * l)) * (br m' (f l) * l) := by
    intro m m' l
    rw [hB, hfeq]; group
  have h1m : ∀ l : L, br 1 (f l) * l = l := by
    have : ∀ k, br 1 k = 1 := by
      intro k
      have := hB 1 1 k
      simp only [mul_one, one_mul, inv_one] at this
      exact mul_left_cancel (a := br 1 k) (by rw [mul_one]; exact this.symm)
    intro l; rw [this]; simp
  let e : M → MulAut L := fun m =>
    { toFun := fun l => br m (f l) * l
      invFun := fun l => br m⁻¹ (f l) * l
      left_inv := by
        intro l
        have := hcomp m⁻¹ m l
        rw [inv_mul_cancel, h1m] at this
        exact this.symm
      right_inv := by
        intro l
        have := hcomp m m⁻¹ l
        rw [mul_inv_cancel, h1m] at this
        exact this.symm
      map_mul' := hmul m }
  refine ⟨{ toFun := e, map_one' := ?_, map_mul' := ?_ }, fun m l => rfl, ?_, ?_⟩
  · ext l; exact h1m l
  · intro m m'; ext l; exact hcomp m m' l
  · intro m l; exact hfeq m l
  · intro l l'
    show br (f l) (f l') * l' = _
    rw [h2]; group
