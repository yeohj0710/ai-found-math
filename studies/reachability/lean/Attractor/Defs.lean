import Mathlib
import Attractor.TextPotential

/-!
# Shared definitions for the size bound (Sections 2 to 4)

Texts are functions `T : ℤ → α`, zero outside `[0,n)`. Words are lists. Everything that is decoded
is a set of words `S T m`.
-/

open Finset

namespace Attractor

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α]

/-- the word `T[a, a+m)` -/
def W (T : ℤ → α) (a : ℤ) (m : ℕ) : List α := (List.range m).map fun i : ℕ => T (a + i)

/-- `S_m`, the set of words of length `m` of the padded text -/
def S (T : ℤ → α) (m : ℕ) : Set (List α) := Set.range fun a => W T a m

/-- `T` is a padded text of length `n` -/
structure Padded (n : ℕ) (T : ℤ → α) : Prop where
  out : ∀ p, p < 0 ∨ (n : ℤ) ≤ p → T p = 0
  ins : ∀ p, 0 ≤ p → p < n → T p ≠ 0

open Classical in
/-- `μ` on `P` is the extended solution of the linear program: every nonempty word of the padded text
has mass at least one on the union of its occurrences (Lemma 2.1) -/
structure Marked (n : ℕ) (T : ℤ → α) (P : Finset ℤ) (μ : ℤ → ℝ) : Prop where
  padded : Padded n T
  npos : 0 < n
  range : ∀ p ∈ P, -1 ≤ p ∧ p ≤ n
  pos : ∀ p ∈ P, 0 < μ p
  cov : ∀ (a : ℤ) (m : ℕ), 0 < m →
    1 ≤ ∑ p ∈ P.filter (fun p => ∃ c : ℤ, W T c m = W T a m ∧ c ≤ p ∧ p < c + m), μ p

/-- the total mass `G` -/
noncomputable def mass (P : Finset ℤ) (μ : ℤ → ℝ) : ℝ := ∑ p ∈ P, μ p

/-- the steps `(i, j)`: scale `u = 2^i`, length `m = (24 + 6 j) u`, used while `m < n` -/
def steps (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range 4).filter fun s => (24 + 6 * s.2) * 2 ^ s.1 < n

/-- The window `[a, a + m + 6u)` is of the second kind in Lemma 3.2: except for at most `8u` letters
on either side it has a period at most `u`. -/
def RunWindow (T : ℤ → α) (u m : ℕ) (a : ℤ) : Prop :=
  ∃ (v : ℤ) (f : ℤ → α), 0 < v ∧ v ≤ u ∧ Function.Periodic f v ∧
    ∀ x, a + 8 * u ≤ x → x < a + m - 2 * u → T x = f x

/-- `V(p,d)`, given by offset and length, occurs inside `[a, a+L)` -/
def InW (T : ℤ → α) (o : ℤ) (k L : ℕ) (p a : ℤ) : Prop :=
  ∃ c : ℤ, a ≤ c ∧ c + k ≤ a + L ∧ ∀ i : ℕ, i < k → T (c + i) = T (p + o + i)

open Classical in
/-- the potential `z(p, 2^i)`: `A i` holds one start for every word of length `64 * 2^i`, `x i` the
masses, `(o, k)` the direction -/
noncomputable def zpot (T : ℤ → α) (o : ℕ → ℤ) (k : ℕ → ℕ) (A : ℕ → Finset ℤ) (x : ℕ → ℤ → ℝ)
    (i : ℕ) (p : ℤ) : ℝ :=
  ∑ a ∈ (A i).filter (fun a => InW T (o (2 ^ i)) (k (2 ^ i)) (64 * 2 ^ i) p a), x i a

/-- **The runs module.** One code for the runs, for every step, such that
* it can be read from the front of a longer bit string by a reader who knows `S T m`, and then every
  window of the second kind is known;
* over all steps it has `O(G log n)` bits. The constant does not depend on the alphabet. -/
def RunsModule : Prop :=
  ∃ C : ℝ, ∀ (α : Type) [LinearOrder α] [Fintype α] [Zero α],
    ∃ code : ℕ → ℕ → (ℤ → α) → List Bool,
      (∀ (n u m : ℕ) (T T' : ℤ → α) (s s' : List Bool), Padded n T → Padded n T' → 0 < u →
        24 * u ≤ m → m ≤ 42 * u → S T m = S T' m → code u m T ++ s = code u m T' ++ s' →
        s = s' ∧ (∀ a, RunWindow T u m a → W T a (m + 6 * u) ∈ S T' (m + 6 * u)) ∧
          (∀ a, RunWindow T' u m a → W T' a (m + 6 * u) ∈ S T (m + 6 * u))) ∧
      (∀ (n : ℕ) (T : ℤ → α) (P : Finset ℤ) (μ : ℤ → ℝ), Marked n T P μ →
        ∑ s ∈ steps n, ((code (2 ^ s.1) ((24 + 6 * s.2) * 2 ^ s.1) T).length : ℝ) ≤
          C * mass P μ * Real.logb 2 (n + 2))

end Attractor
