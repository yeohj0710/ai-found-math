import Mathlib

/-! All definitions used in the statements. -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
/-! ### Digraphs, cycles, feedback vertex sets -/
section
variable {V : Type*}
/-- `Step G v w r`: a directed walk with `r` arcs from `v` to `w` -/
inductive Step (G : V → V → Prop) (v : V) : V → ℕ → Prop
  | nil : Step G v v 0
  | step {w x : V} {r : ℕ} : Step G v w r → G w x → Step G v x (r+1)
/-- every closed walk with at least one arc has at least `g` arcs (equivalently: every directed cycle has length at least `g`) -/
def GirthGe (G : V → V → Prop) (g : ℕ) : Prop := ∀ v r, Step G v v r → 0 < r → g ≤ r
/-- the digraph restricted to a vertex set -/
def On (G : V → V → Prop) (A : Finset V) : V → V → Prop := fun v w => v ∈ A ∧ w ∈ A ∧ G v w
/-- no closed walk, hence no directed cycle, inside `A` -/
def Acyc (G : V → V → Prop) (A : Finset V) : Prop := ∀ v, ¬ Relation.TransGen (On G A) v v
variable [Fintype V]
/-- `S` meets every directed cycle -/
def FVS (G : V → V → Prop) (S : Finset V) : Prop := Acyc G Sᶜ
/-- a feedback vertex set of least size -/
def MinFVS (G : V → V → Prop) (S : Finset V) : Prop := FVS G S ∧ ∀ S', FVS G S' → S.card ≤ S'.card
end
/-- there is a digraph on `n` vertices of girth at least `g` in which some least feedback vertex set contains a directed cycle -/
def Good (g n : ℕ) : Prop := ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop) (S : Finset V),
    Fintype.card V = n ∧ GirthGe G g ∧ MinFVS G S ∧ ¬ Acyc G S
/-- the least number of vertices of such a digraph -/
noncomputable def minOrder (g : ℕ) : ℕ := sInf {n | Good g n}
end CyclicFeedback
