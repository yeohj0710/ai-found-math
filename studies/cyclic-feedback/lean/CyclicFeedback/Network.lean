import Mathlib

/-! Walks with lengths and cuts in networks. -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
variable {V : Type*}
/-! ### Directed graphs: a finite set `E` of arcs -/
/-- `Walk E l u v r`: there is a directed walk from `u` to `v` along arcs in `E` whose lengths add up to `r`. -/
inductive Walk (E : Finset (V × V)) (l : V × V → ℝ) (u : V) : V → ℝ → Prop
  | nil : Walk E l u u 0
  | step {v w : V} {r : ℝ} : Walk E l u v r → (v, w) ∈ E → Walk E l u w (r + l (v, w))
/-- `u` reaches `v` along arcs in `E` -/
def Reach (E : Finset (V × V)) : V → V → Prop := Relation.ReflTransGen fun a b => (a, b) ∈ E
/-- feasible lengths: every walk from a terminal to a terminal with smaller index has length at least one -/
def Feasible {k : ℕ} (E : Finset (V × V)) (u : Fin k → V) (l : V × V → ℝ) : Prop :=
  (∀ e ∈ E, 0 ≤ l e) ∧ ∀ i j, j < i → ∀ r, Walk E l (u i) (u j) r → 1 ≤ r
/-- a cut: after deleting `D` no terminal reaches a terminal with smaller index -/
def IsCut {k : ℕ} (E : Finset (V × V)) (u : Fin k → V) (D : Finset (V × V)) : Prop :=
  D ⊆ E ∧ ∀ i j, j < i → ¬ Reach (E \ D) (u i) (u j)

/-- feasible lengths for skew multicut: every walk from `s i` to `t j` with `j ≤ i` has length at least one -/
def SkewFeasible {k : ℕ} (E : Finset (V × V)) (s t : Fin k → V) (l : V × V → ℝ) : Prop :=
  (∀ e ∈ E, 0 ≤ l e) ∧ ∀ i j, j ≤ i → ∀ r, Walk E l (s i) (t j) r → 1 ≤ r
/-- a skew multicut: after deleting `D` no `s i` reaches a `t j` with `j ≤ i` -/
def IsSkewCut {k : ℕ} (E : Finset (V × V)) (s t : Fin k → V) (D : Finset (V × V)) : Prop :=
  D ⊆ E ∧ ∀ i j, j ≤ i → ¬ Reach (E \ D) (s i) (t j)
/-! ### Undirected graphs: a finite set `E` of unordered pairs -/
/-- walks in an undirected graph with edge set `E`, of total length `r` -/
inductive UWalk (E : Finset (Sym2 V)) (l : Sym2 V → ℝ) (u : V) : V → ℝ → Prop
  | nil : UWalk E l u u 0
  | step {v w : V} {r : ℝ} : UWalk E l u v r → s(v, w) ∈ E → UWalk E l u w (r + l s(v, w))
/-- `u` and `v` are joined by edges in `E` -/
def UReach (E : Finset (Sym2 V)) : V → V → Prop := Relation.ReflTransGen fun a b => s(a, b) ∈ E
/-- feasible lengths for undirected skew multicut -/
def USkewFeasible {k : ℕ} (E : Finset (Sym2 V)) (s t : Fin k → V) (l : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ E, 0 ≤ l e) ∧ ∀ i j, j ≤ i → ∀ r, UWalk E l (s i) (t j) r → 1 ≤ r
/-- an undirected skew multicut -/
def IsUSkewCut {k : ℕ} (E : Finset (Sym2 V)) (s t : Fin k → V) (D : Finset (Sym2 V)) : Prop :=
  D ⊆ E ∧ ∀ i j, j ≤ i → ¬ UReach (E \ D) (s i) (t j)
/-! ### Iterated logarithm -/
/-- towers: `1, 2, 4, 16, 65536, ...` -/
def TT : ℕ → ℕ
  | 0 => 1
  | h+1 => 2^(TT h)
lemma lt_TT (h : ℕ) : h < TT h := by
  induction h with
  | zero => simp [TT]
  | succ h ih => have := Nat.lt_two_pow_self (n := TT h); simp only [TT]; omega
lemma lt_TT' (h : ℕ) : TT h ≤ TT (h+1) := Nat.lt_two_pow_self.le
/-- the iterated base-two logarithm: the least `h` with `k ≤ TT h` -/
def lst (k : ℕ) : ℕ := Nat.find (⟨k, (lt_TT k).le⟩ : ∃ h, k ≤ TT h)
/-! ### The linear program and the cheapest cut -/
/-- value of the distance linear program: the least total cost `∑ c l` of feasible lengths `l` -/
noncomputable def LPval {ι : Type*} (E : Finset ι) (c : ι → ℝ) (Feas : (ι → ℝ) → Prop) : ℝ := sInf {x | ∃ l, Feas l ∧ x = ∑ e ∈ E, c e * l e}
/-- least cost of a cut -/
noncomputable def OPTval {ι : Type*} (c : ι → ℝ) (Cut : Finset ι → Prop) : ℝ := sInf {x | ∃ D, Cut D ∧ x = ∑ e ∈ D, c e}
end CyclicFeedback
