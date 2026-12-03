import OMAStatements.S_mo_36712
import Mathlib

namespace OMAsol
open OMA.S_mo_36712

theorem divisible_roots (n : ℕ) (hn : n ≠ 0) (u : Roots) : ∃ y : Roots, y ^ n = u := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (u : AlgebraicClosure ℚ) (Nat.pos_of_ne_zero hn)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hy
    exact u.ne_zero hy.symm
  exact ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩

theorem ext_hom {P Q : Type} [CommGroup P] [CommGroup Q] (f : P →* Q) (g : P →* Roots)
    (h : ∀ x, f x = 1 → g x = 1) : ∃ k : Q →* Roots, ∀ x, k (f x) = g x := by
  have hdiv : ∀ (n : ℤ), n ≠ 0 → ∀ y : Additive Roots, ∃ z : Additive Roots, n • z = y := by
    intro n hn y
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · obtain ⟨r, hr⟩ := divisible_roots m (by omega) y.toMul
      exact ⟨Additive.ofMul r, Additive.toMul.injective (by simpa using hr)⟩
    · obtain ⟨r, hr⟩ := divisible_roots m (by omega) y.toMul
      exact ⟨Additive.ofMul r⁻¹, Additive.toMul.injective (by simpa using hr)⟩
  classical
  letI : DivisibleBy (Additive Roots) ℤ :=
    { div := fun y n => if hn : n = 0 then 0 else Classical.choose (hdiv n hn y)
      div_zero := fun y => by simp
      div_cancel := fun {n} y hn => by
        simp only [dif_neg hn]
        exact Classical.choose_spec (hdiv n hn y) }
  have hB : Module.Baer ℤ (Additive Roots) := Module.Baer.of_divisible _
  let i : Additive (P ⧸ f.ker) →ₗ[ℤ] Additive Q :=
    (MonoidHom.toAdditive (QuotientGroup.kerLift f)).toIntLinearMap
  let g' : Additive (P ⧸ f.ker) →ₗ[ℤ] Additive Roots :=
    (MonoidHom.toAdditive (QuotientGroup.lift f.ker g h)).toIntLinearMap
  obtain ⟨k', hk'⟩ := Module.Baer.extension_property hB i
    (fun x y hxy => QuotientGroup.kerLift_injective f hxy) g'
  refine ⟨{ toFun := fun q => (k' (Additive.ofMul q)).toMul
            map_one' := by simpa using map_zero k'
            map_mul' := fun x y => by simpa using map_add k' (Additive.ofMul x) (Additive.ofMul y) }, fun x => ?_⟩
  have := LinearMap.congr_fun hk' (Additive.ofMul (QuotientGroup.mk x : P ⧸ f.ker))
  have h2 := congrArg Additive.toMul this
  simp only [i, g'] at h2
  simp at h2
  show Additive.toMul (k' (Additive.ofMul (f x))) = g x
  rw [h2]
  rfl

end OMAsol

open OMA.S_mo_36712 OMAsol in
theorem OMA.solution : type_of% @OMA.S_mo_36712.main := by
  intro A _ _ _ _ _ _ c hc hinv χ hχ
  constructor
  · rintro ⟨ψ, -, hψ⟩ a ha
    rw [hψ a, ha, div_self']
  · intro hfix
    let d : A →* A :=
      { toFun := fun a => c a / a
        map_one' := by simp
        map_mul' := fun a b => by simp [mul_div_mul_comm] }
    have hd : Continuous d := hc.div' continuous_id
    have hK : IsClosed ((χ.ker : Set A)ᶜ) := hχ.isClosed_compl
    have hVo : IsOpen (d '' ((χ.ker : Set A)ᶜ))ᶜ := ((hK.isCompact.image hd).isClosed).isOpen_compl
    have h1 : (1 : A) ∈ (d '' ((χ.ker : Set A)ᶜ))ᶜ := by
      rintro ⟨a, ha, h1⟩
      have : c a = a := div_eq_one.mp (show c a / a = 1 from h1)
      exact ha (hfix a this)
    obtain ⟨V, hVc, h1V, hVV⟩ := compact_exists_isClopen_in_isOpen hVo h1
    obtain ⟨W, hW⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hVc h1V
    let π := QuotientGroup.mk' (W : Subgroup A)
    obtain ⟨k, hk⟩ := ext_hom (π.comp d) χ (by
      intro x hx
      have hdx : d x ∈ W := (QuotientGroup.eq_one_iff _).mp hx
      by_contra hne
      exact hVV (hW hdx) ⟨x, hne, rfl⟩)
    refine ⟨k.comp π, Subgroup.isOpen_mono (H₁ := (W : Subgroup A)) (fun w hw => ?_) W.isOpen, ?_⟩
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
        show π w = 1 from (QuotientGroup.eq_one_iff w).mpr hw, map_one]
    · intro a
      calc χ a = k (π (d a)) := (hk a).symm
        _ = _ := by simp [d]
