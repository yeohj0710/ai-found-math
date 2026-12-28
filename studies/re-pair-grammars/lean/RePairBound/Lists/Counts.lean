import RePairBound.Lists.Main

/-! Theorem 5 of paper 4 for words with counts. This module was written by the session that reviewed the others. -/

open Finset
set_option linter.all false
namespace RP.Li
variable {α : Type} [DecidableEq α]
/-- score with counts, as in Section 9: the sum of `a_i` times the disjoint matches in word `i` -/
def wscore (x y : α ⊕ ℕ) (T : List (ℕ × List (α ⊕ ℕ))) : ℕ := (T.map fun p => p.1 * cnt x y p.2).sum
/-- byte-pair encoding on a list of words with counts -/
inductive WBPE (S : List (ℕ × List α)) : ℕ → List (ℕ × List (α ⊕ ℕ)) → Prop
  | start : WBPE S 0 (S.map fun p => (p.1, p.2.map Sum.inl))
  | step {t : ℕ} {T : List (ℕ × List (α ⊕ ℕ))} (x y : α ⊕ ℕ) : WBPE S t T → 1 ≤ wscore x y T → (∀ u v, wscore u v T ≤ wscore x y T) → WBPE S (t+1) (T.map fun p => (p.1, rep x y (Sum.inr t) p.2))
/-- each word as often as its count says -/
def wlist {β : Type*} (T : List (ℕ × List β)) : List (List β) := T.flatMap fun p => List.replicate p.1 p.2
lemma wlist_map {β γ : Type*} (f : List β → List γ) : ∀ T : List (ℕ × List β), wlist (T.map fun p => (p.1, f p.2)) = (wlist T).map f
  | [] => rfl
  | p :: T => by
    have := wlist_map f T
    unfold wlist at *; rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, this, List.map_replicate]
lemma wlist_sum {β : Type*} (f : List β → ℕ) : ∀ T : List (ℕ × List β), ((wlist T).map f).sum = (T.map fun p => p.1 * f p.2).sum
  | [] => rfl
  | p :: T => by
    have := wlist_sum f T
    unfold wlist at *; rw [List.flatMap_cons, List.map_append, List.sum_append, this, List.map_replicate, List.sum_replicate, List.map_cons, List.sum_cons, smul_eq_mul]
lemma WBPE.bpe {S : List (ℕ × List α)} {t : ℕ} {T : List (ℕ × List (α ⊕ ℕ))} (h : WBPE S t T) : BPE (wlist S) t (wlist T) := by
  induction h with
  | start => rw [wlist_map]; exact BPE.start
  | @step t T x y _ h1 mx ih =>
    have e : ∀ u v, score u v (wlist T) = wscore u v T := fun u v => wlist_sum (cnt u v) T
    rw [wlist_map]; exact BPE.step x y ih (by rw [e]; exact h1) fun u v => by rw [e, e]; exact mx u v
/-- **Theorem 5 of paper 4**, for a list of words with counts -/
theorem bpe_counts (k : ℕ) : ∃ C : ℝ, ∀ (α : Type) [DecidableEq α] (S : List (ℕ × List α)) (_ : ∀ p ∈ S, p.2 ≠ []) (g : Grammar α) (_ : ∀ p ∈ S, ∃ v, g.exp v = p.2) (h : ℕ) (_ : ∀ v, g.rk v < h) (t : ℕ) (T : List (ℕ × List (α ⊕ ℕ))) (_ : WBPE S t T),
    (t:ℝ)^k * ((T.map fun p => p.1 * (p.2.length - 1)).sum : ℕ) ≤ C * ((S.map fun p => p.1 * (p.2.length - 1)).sum : ℕ) * g.size^(k*(k+1)/2) * (Nat.log 2 (S.map fun p => p.1 * p.2.length).sum + 6 : ℝ)^(k*(k+5)/2) * h^k := by
  obtain ⟨C, hC⟩ := bpe_bound k
  refine ⟨C, fun α _ S hS g hg h hh t T hT => ?_⟩
  have mem : ∀ W ∈ wlist S, ∃ p ∈ S, p.2 = W := fun W hW => by
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 hW; exact ⟨p, hp, (List.eq_of_mem_replicate h).symm⟩
  have := hC α (wlist S) (fun W hW => by obtain ⟨p, hp, rfl⟩ := mem W hW; exact hS p hp) g (fun W hW => by obtain ⟨p, hp, rfl⟩ := mem W hW; exact hg p hp) h hh t (wlist T) hT.bpe
  unfold excess at this
  rwa [wlist_sum, wlist_sum, wlist_sum] at this
end RP.Li
