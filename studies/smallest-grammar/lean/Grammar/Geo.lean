import Mathlib

/-! # A sum of minima over geometric scales -/

open Finset

namespace Grammar

theorem geo_aux {g β : ℝ} (hg : 0 < g) (hβ : 3 / 2 ≤ β) (J : ℕ) : ∀ y : ℝ, 0 < y →
    ∑ i ∈ range J, min g (y / β ^ i) ≤
      if y < g then 3 * y else g * (4 + Real.log (y / g) / Real.log β) := by
  have hb : 0 < β := by linarith
  have hl : 0 < Real.log β := Real.log_pos (by linarith)
  induction J with
  | zero =>
    intro y hy
    rw [range_zero, sum_empty]
    split_ifs with h
    · positivity
    · have : 0 ≤ Real.log (y / g) := Real.log_nonneg ((one_le_div hg).2 (not_lt.1 h))
      positivity
  | succ J ih =>
    intro y hy
    rw [sum_range_succ', pow_zero, div_one]
    have e : ∀ i, y / β ^ (i + 1) = y / β / β ^ i := fun i => by rw [pow_succ]; field_simp
    simp only [e]
    have h1 := ih (y / β) (by positivity)
    have h3 : y / β ≤ 2 / 3 * y := by rw [div_le_iff₀ hb]; nlinarith
    by_cases hy1 : y < g
    · rw [if_pos (by linarith)] at h1
      rw [if_pos hy1]
      have := min_le_right g y
      linarith
    · rw [if_neg hy1]
      have h2 := min_le_left g y
      have hn : 0 ≤ Real.log (y / g) := Real.log_nonneg ((one_le_div hg).2 (not_lt.1 hy1))
      split_ifs at h1 with h4
      · have : 0 ≤ Real.log (y / g) / Real.log β := by positivity
        nlinarith
      · have e2 : Real.log (y / β / g) / Real.log β = Real.log (y / g) / Real.log β - 1 := by
          rw [show y / β / g = y / g / β by field_simp, Real.log_div (by positivity) hb.ne',
            sub_div, div_self hl.ne']
        rw [e2] at h1
        nlinarith

theorem geo {g β y : ℝ} (hg : 0 < g) (hβ : 3 / 2 ≤ β) (hy : g ≤ y) (J : ℕ) :
    ∑ i ∈ range J, min g (y / β ^ i) ≤ g * (4 + Real.log (y / g) / Real.log β) := by
  have := geo_aux hg hβ J y (hg.trans_le hy)
  rwa [if_neg (not_lt.2 hy)] at this

end Grammar
