import OMAStatements.S_arxiv_2004_12025
import Mathlib
open OMA.S_arxiv_2004_12025
namespace Work
lemma bounds (χ : ℝ → ℝ) (hr : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hl : ∀ s ≤ -1, χ s = -1) (hu : ∀ s ≥ 1, χ s = 1)
    (hn : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s)
    (hp : ∀ s ∈ Set.Icc 0 1, s ≤ χ s)
    (a b : ℝ) (hab : a ≤ b) :
    a ≤ regularize χ a b ∧ regularize χ a b ≤ b ∧
    b + 2 * min a 0 ≤ regularize χ a b ∧
    regularize χ a b ≤ a + 2 * max b 0 := by
  by_cases he : a = b
  · subst b
    simp [regularize]
    all_goals nlinarith [min_le_left a 0, min_le_right a 0,
      le_max_left a 0, le_max_right a 0]
  have hd : 0 < b-a := by
    by_contra h
    apply he
    linarith
  let q := (b+a)/(b-a)
  have hq : q * (b-a) = b+a := div_mul_cancel₀ _ (ne_of_gt hd)
  have hrq := hr q
  have hlo := mul_nonneg (le_of_lt hd) (show 0 ≤ χ q + 1 by linarith [hrq.1])
  have hhi := mul_nonneg (le_of_lt hd) (show 0 ≤ 1 - χ q by linarith [hrq.2])
  change a ≤ (b+a)/2+(b-a)/2*χ q ∧ _
  have ha := min_le_left a 0
  have ha0 := min_le_right a 0
  have hb := le_max_left b 0
  have hb0 := le_max_right b 0
  refine ⟨by nlinarith, by dsimp [regularize]; change (b+a)/2+(b-a)/2*χ q ≤ b; nlinarith, ?_, ?_⟩
  · change b + 2 * min a 0 ≤ (b+a)/2+(b-a)/2*χ q
    by_cases h1 : 1 ≤ q
    · rw [hu q h1]; nlinarith
    by_cases h0 : 0 ≤ q
    · have hh := hp q ⟨h0, le_of_not_ge h1⟩
      have hm := mul_nonneg (le_of_lt hd) (sub_nonneg.mpr hh)
      nlinarith
    · have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h0) (le_of_lt hd)
      nlinarith
  · change (b+a)/2+(b-a)/2*χ q ≤ a + 2 * max b 0
    by_cases h1 : q ≤ -1
    · rw [hl q h1]; nlinarith
    by_cases h0 : q ≤ 0
    · have hh := hn q ⟨le_of_not_ge h1, h0⟩
      have hm := mul_nonneg (le_of_lt hd) (sub_nonneg.mpr hh)
      nlinarith
    · have hm := mul_nonneg (le_of_lt hd) (le_of_not_ge h0)
      nlinarith

lemma step (χ : ℝ → ℝ)
    (hb : ∀ a b, a ≤ b → a ≤ regularize χ a b ∧ regularize χ a b ≤ b ∧
      b + 2 * min a 0 ≤ regularize χ a b ∧ regularize χ a b ≤ a + 2 * max b 0)
    (a b z : ℝ) (hab : a ≤ b) :
    |regularize χ (min z a) (max z b) - regularize χ a b| ≤ 2 * |z| := by
  have h := hb a b hab
  have hz := abs_nonneg z
  have hzl := neg_abs_le z
  have hzu := le_abs_self z
  by_cases hza : z ≤ a
  · rw [min_eq_left hza, max_eq_right (hza.trans hab)]
    have hh := hb z b (hza.trans hab)
    have hma : -|z| ≤ min a 0 := le_min (by linarith) (by linarith)
    have hmz : -|z| ≤ min z 0 := le_min hzl (by linarith)
    apply abs_le.mpr
    constructor <;> linarith [h.2.1, h.2.2.1, hh.2.1, hh.2.2.1]
  · by_cases hzb : b ≤ z
    · rw [min_eq_right (by linarith), max_eq_left hzb]
      have hh := hb a z (hab.trans hzb)
      have hmb : max b 0 ≤ |z| := max_le (by linarith) hz
      have hmz : max z 0 ≤ |z| := max_le hzu hz
      apply abs_le.mpr
      constructor <;> linarith [h.1, h.2.2.2, hh.1, hh.2.2.2]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      simp <;> positivity
lemma extrema (xs : List ℝ) : xs = [] ∨ ∃ a b, xs.min? = some a ∧ xs.max? = some b ∧ a ≤ b := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    right
    rcases ih with rfl | ⟨a,b,ha,hb,hab⟩
    · exact ⟨x,x,by simp,by simp,le_refl x⟩
    · refine ⟨min x a, max x b, ?_, ?_, ?_⟩
      · simp [List.min?_cons, ha]
      · simp [List.max?_cons, hb]
      · exact (min_le_left x a).trans (le_max_left x b)
end Work
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main := by
  intro χ hc ho hr hl hu hd hn hp z xs
  have hb := Work.bounds χ hr hl hu hn hp
  rcases Work.extrema xs with rfl | ⟨a,b,ha,hbb,hab⟩
  · simp [multiplier, regularize] <;> nlinarith [abs_nonneg z]
  · simpa [multiplier, List.min?_cons, List.max?_cons, ha, hbb] using Work.step χ hb a b z hab
