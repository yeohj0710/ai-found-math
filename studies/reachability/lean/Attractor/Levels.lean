import Mathlib

/-!
# Summing over the side lengths `k = 2^j` (Corollary 4.5 and Proposition 4.11, arithmetic part)
-/

open Finset

namespace Attractor

/-- only `3 log₂⁺(a/b)` levels `j ≥ 1` have `a > k^{1/3} b` with `k = 2^j` -/
theorem level_count {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ (2:ℝ) ^ ((j:ℝ) / 3) * b < a) :
    (J.card : ℝ) ≤ 3 * max 0 (Real.logb 2 (a / b)) := by
  have low : ∀ j ∈ J, (j:ℝ) < 3 * Real.logb 2 (a / b) := by
    intro j hj
    have h1 : (2:ℝ) ^ ((j:ℝ) / 3) < a / b := (lt_div_iff₀ hb).2 (hJ j hj).2
    have h2 := (Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos ha hb)).2 h1
    linarith
  rcases J.eq_empty_or_nonempty with h | ⟨j₀, hj₀⟩
  · subst h; simp
  have pos : 0 ≤ 3 * Real.logb 2 (a / b) := (Nat.cast_nonneg j₀).trans (low j₀ hj₀).le
  have sub : J ⊆ Icc 1 ⌊3 * Real.logb 2 (a / b)⌋₊ := fun j hj =>
    mem_Icc.2 ⟨(hJ j hj).1, Nat.le_floor (low j hj).le⟩
  have h1 : J.card ≤ ⌊3 * Real.logb 2 (a / b)⌋₊ := by simpa using card_le_card sub
  calc (J.card : ℝ) ≤ (⌊3 * Real.logb 2 (a / b)⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ 3 * Real.logb 2 (a / b) := Nat.floor_le pos
    _ ≤ 3 * max 0 (Real.logb 2 (a / b)) := by
        have := le_max_right 0 (Real.logb 2 (a / b)); linarith

/-- the bounds `k^{-1/3}` of the one-level lemma sum to a constant -/
theorem level_sum (N : ℕ) : ∑ j ∈ range N, (2:ℝ) ^ (-(j:ℝ) / 3) ≤ 5 := by
  set r : ℝ := (2:ℝ) ^ (-(1:ℝ) / 3) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have r3 : r ^ 3 = 1 / 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have r1 : r ≤ 4 / 5 := by
    by_contra h
    push_neg at h
    have : (4 / 5 : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [r3] at this
    norm_num at this
  have e : ∀ j : ℕ, (2:ℝ) ^ (-(j:ℝ) / 3) = r ^ j := by
    intro j
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [sum_congr rfl fun j _ => e j]
  have h := geom_sum_mul r N
  have hp : 0 ≤ r ^ N := by positivity
  have hs : 0 ≤ ∑ j ∈ range N, r ^ j := sum_nonneg fun j _ => by positivity
  nlinarith

end Attractor
