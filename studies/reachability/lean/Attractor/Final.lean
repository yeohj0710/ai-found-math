import Attractor.Main
import Attractor.Runs2

/-!
# Theorem 4.12

The size bound without any hypothesis, and its corollary for string attractors.
-/

namespace Attractor

/-- Theorem 4.12 -/
theorem sizeBound : SizeBound := sizeBound_of_runs runs_module

/-- `γ` is reachable: for every `n` one lossless code spends `O(|Γ| log n)` bits on every string of
length `n` with a string attractor `Γ` -/
theorem reachable : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ enc : (Fin n → Fin n) → List Bool,
    Function.Injective enc ∧ ∀ (T : Fin n → Fin n) (Γ : Finset (Fin n)), IsAttractor T Γ →
      ((enc T).length : ℝ) ≤ C * Γ.card * Real.logb 2 (n + 2) :=
  reachable_of_sizeBound sizeBound

end Attractor
