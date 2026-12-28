import RePairBound.Depth.Main
import RePairBound.Small.Closed

/-! The same for any grammar, with no condition on its depth and no cited theorem. -/

set_option linter.all false
namespace RP.Bal
/-- **Re-Pair and small grammars, for every grammar.** `S ≤ 36 L⁴ · exp √(2 ln(6n) ln(7188480 g L²))`, with no condition on the depth and no cited theorem. -/
theorem re_pair_exp {α : Type*} [DecidableEq α] {s : List α} (s0 : s ≠ []) (g : Grammar α) (hg : g.exp g.start = s) {t : ℕ} {T : List (α ⊕ ℕ)} (hr : RePair s t T) (stop : ∀ u v, cnt u v T ≤ 1) :
    ((2 * t + T.length : ℕ) : ℝ) ≤ 36 * (Nat.log 2 s.length + 6 : ℝ)^4 * Real.exp (√(2 * Real.log (6 * s.length) * Real.log (7188480 * g.size * (Nat.log 2 s.length + 6 : ℝ)^2))) := by
  obtain ⟨g', h1, h2, h3⟩ := shallow s0 g hg
  refine (RP.re_pair_exp s0 g' h1 hr stop h3).trans ?_
  have n1 : (1:ℝ) ≤ s.length := by exact_mod_cast List.length_pos_iff.2 s0
  have l0 : (0:ℝ) ≤ Nat.log 2 s.length := by positivity
  have g1 : (1:ℝ) ≤ g'.size := by
    obtain ⟨B, _⟩ := g'.hier3 h1 s0 h3
    exact_mod_cast B.G1
  have g2 : (g'.size : ℝ) ≤ 12 * g.size := by exact_mod_cast h2
  have a : Real.log (599040 * g'.size * (Nat.log 2 s.length + 6 : ℝ)^2) ≤ Real.log (7188480 * g.size * (Nat.log 2 s.length + 6 : ℝ)^2) := by
    refine Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  have b : 0 ≤ 2 * Real.log (6 * s.length) := by have := Real.log_nonneg (show (1:ℝ) ≤ 6 * s.length by linarith)
                                                 linarith
  have c := Real.exp_le_exp.2 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left a b))
  have e : 9 * (Nat.log 2 s.length + 6 : ℝ)^2 * ((4 * (Nat.log 2 s.length + 6)^2 : ℕ) : ℝ) = 36 * (Nat.log 2 s.length + 6 : ℝ)^4 := by push_cast; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left c (by positivity)
end RP.Bal
