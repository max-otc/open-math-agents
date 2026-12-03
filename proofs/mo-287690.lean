import OMAStatements.S_mo_287690
import Mathlib

namespace Adversary
open OMA.S_mo_287690

lemma unique {step g h p r} (hp : Returns step g h p) (hr : Returns step g h r) : p = r := by
  induction hp with
  | done hd =>
    cases hr with
    | done he => simpa [hd] using he
    | query he _ => simp [hd] at he
  | query hd ht ih =>
    cases hr with
    | done he => simp [hd] at he
    | query he hr =>
      have eq := Sum.inr.inj (hd.symm.trans he)
      subst eq
      exact ih hr

lemma trace {step h p} (hp : Returns step (fun x : ℝ => x) h p) :
    ∃ B : ℝ, ∀ g : ℝ → ℝ, (∀ q, q ≤ B → g q = q) → Returns step g h p := by
  induction hp with
  | done hd => exact ⟨0, fun g hg => Returns.done hd⟩
  | @query h p q hd ht ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B q, ?_⟩
    intro g hg
    apply Returns.query hd
    rw [hg q (le_max_right _ _)]
    exact hB g (fun t ht => hg t (ht.trans (le_max_left _ _)))

end Adversary

open OMA.S_mo_287690
 theorem OMA.solution : type_of% @OMA.S_mo_287690.main := by
  intro ε hε ⟨step, hs⟩
  obtain ⟨p, hp, hopt⟩ := hs (fun x => x)
  have hid : ErrorBound (fun x => x) 1 0 0 := by
    intro x hx
    simp
  have hb := hopt 1 0 0 hid
  simp only [zero_add] at hb
  have ha : 0 < p.1 := by
    by_contra hn
    have hn : p.1 ≤ 0 := le_of_not_gt hn
    have hx : 0 < |p.2| + ε + 1 := by positivity
    have he := (abs_le.mp (hb (|p.2| + ε + 1) hx)).2
    have hm := mul_nonpos_of_nonpos_of_nonneg hn (le_of_lt hx)
    have hab := le_abs_self p.2
    dsimp at he
    linarith
  obtain ⟨B, hB⟩ := Adversary.trace hp
  let x₀ : ℝ := (|B| + |p.2| + 1) / p.1
  have hx₀ : 0 < x₀ := div_pos (by positivity) ha
  have hprod : p.1 * x₀ = |B| + |p.2| + 1 := by
    dsimp [x₀]
    field_simp
  let y₀ := p.1 * x₀ + p.2
  have hy₀ : B < y₀ := by
    dsimp [y₀]
    have h1 := le_abs_self B
    have h2 := neg_abs_le p.2
    linarith
  let b₀ := |y₀| + 1
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  let g : ℝ → ℝ := fun y => if y = y₀ then x₀ + b₀ + ε + 1 else y
  have hret : Returns step g [] p := by
    apply hB g
    intro q hq
    have hne : q ≠ y₀ := by intro he; subst q; linarith
    simp [g, hne]
  have hcomp : ErrorBound g 1 b₀ b₀ := by
    intro x hx
    have hne : x + b₀ ≠ y₀ := by
      have hh := le_abs_self y₀
      dsimp [b₀]
      linarith
    simp only [g, one_mul, if_neg hne]
    have he : x - (x + b₀) = -b₀ := by ring
    rw [he, abs_neg, abs_of_pos hb₀]
  obtain ⟨r, hr, hropt⟩ := hs g
  have heq : p = r := Adversary.unique hret hr
  subst r
  have hfail := (abs_le.mp (hropt 1 b₀ b₀ hcomp x₀ hx₀)).1
  have hval : g (p.1 * x₀ + p.2) = x₀ + b₀ + ε + 1 := by simp [g, y₀]
  rw [hval] at hfail
  linarith
