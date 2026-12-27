import CyclicFeedback.Search
import CyclicFeedback.Network

/-! Cut of all wrong-way connections in an ordered network. -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
variable {V : Type*}
lemma Walk.nonneg {E : Finset (V × V)} {l : V × V → ℝ} (hl : ∀ e ∈ E, 0 ≤ l e) {u v : V} {r : ℝ} (h : Walk E l u v r) : 0 ≤ r := by
  induction h with
  | nil => exact le_rfl
  | step _ he ih => have := hl _ he; linarith

section
variable {k : ℕ} (E : Finset (V × V)) (u : Fin k → V) (l : V × V → ℝ)
/-- distances from the terminals with number larger than `j` (numbers `1..k`), and the value 1 -/
def dset (j : ℕ) (v : V) : Set ℝ := {r | r = 1 ∨ ∃ i : Fin k, j ≤ i ∧ Walk E l (u i) v r}
/-- the profile of a vertex -/
noncomputable def prof (j : ℕ) (v : V) : ℝ := if j = 0 then 0 else sInf (dset E u l j v)
variable {E u l}
lemma dset_bdd (hl : ∀ e ∈ E, 0 ≤ l e) (j : ℕ) (v : V) : BddBelow (dset E u l j v) := by
  refine ⟨0, ?_⟩
  rintro r (h | ⟨i, _, h⟩)
  · rw [h]; norm_num
  · exact h.nonneg hl
lemma dset_ne (j : ℕ) (v : V) : (dset E u l j v).Nonempty := ⟨1, Or.inl rfl⟩
lemma dset_nonneg (hl : ∀ e ∈ E, 0 ≤ l e) (j : ℕ) (v : V) : 0 ≤ sInf (dset E u l j v) := by
  refine le_csInf (dset_ne j v) ?_
  rintro r (h | ⟨i, _, h⟩)
  · rw [h]; norm_num
  · exact h.nonneg hl
lemma prof_mono (hl : ∀ e ∈ E, 0 ≤ l e) (v : V) : Monotone fun j => prof E u l j v := by
  intro a b hab
  simp only [prof]
  by_cases h : a = 0
  · rw [if_pos h]; split_ifs
    · exact le_rfl
    · exact dset_nonneg hl b v
  · rw [if_neg h, if_neg (by omega)]
    refine csInf_le_csInf (dset_bdd hl a v) (dset_ne b v) ?_
    rintro r (h | ⟨i, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, by omega, h⟩
lemma prof_step (hl : ∀ e ∈ E, 0 ≤ l e) {e : V × V} (he : e ∈ E) (j : ℕ) : prof E u l j e.2 ≤ prof E u l j e.1 + l e := by
  have h0 := hl e he
  simp only [prof]
  split_ifs with h
  · linarith
  · rw [← sub_le_iff_le_add]
    refine le_csInf (dset_ne j e.1) ?_
    rintro r (h | ⟨i, hi, h⟩)
    · have : sInf (dset E u l j e.2) ≤ 1 := csInf_le (dset_bdd hl j _) (Or.inl rfl)
      rw [h]; linarith
    · have : sInf (dset E u l j e.2) ≤ r + l e := csInf_le (dset_bdd hl j _) (Or.inr ⟨i, hi, h.step he⟩)
      linarith
lemma prof_last (hk : 0 < k) (v : V) : prof E u l k v = 1 := by
  have : dset E u l k v = {1} := by
    ext r; constructor
    · rintro (h | ⟨i, hi, _⟩)
      · exact h
      · have := i.2; omega
    · intro h; exact Or.inl h
  rw [prof, if_neg (by omega), this, csInf_singleton]
lemma prof_low (h : Feasible E u l) (i : Fin k) {j : ℕ} (hj : j ≤ i) : prof E u l j (u i) ≤ 0 := by
  rw [prof]; split_ifs
  · exact le_rfl
  · exact csInf_le (dset_bdd h.1 j _) (Or.inr ⟨i, hj, Walk.nil⟩)
lemma prof_high (h : Feasible E u l) (i : Fin k) {j : ℕ} (hj : (i:ℕ) < j) : 1 ≤ prof E u l j (u i) := by
  rw [prof, if_neg (by omega)]
  refine le_csInf (dset_ne j _) ?_
  rintro r (h' | ⟨a, ha, h'⟩)
  · rw [h']
  · exact h.2 a i (Fin.lt_def.2 (by omega)) r h'
end

/-- **Upper bound.** For every finite digraph with costs `c ≥ 0`, ordered terminals `u 0, ..., u (k-1)` and feasible lengths `l`
there is a cut whose cost is at most `32 log(log₂ k + 2)` times `∑ c l`. -/
theorem linear_cut_upper {k : ℕ} (E : Finset (V × V)) (u : Fin k → V) (c l : V × V → ℝ) (hc : ∀ e ∈ E, 0 ≤ c e) (hF : Feasible E u l) :
    ∃ D, IsCut E u D ∧ ∑ e ∈ D, c e ≤ 32 * Real.log (Nat.log 2 k + 2) * ∑ e ∈ E, c e * l e := by
  have hl := hF.1
  have hcl : ∀ e ∈ E, 0 ≤ c e * l e := fun e he => mul_nonneg (hc e he) (hl e he)
  have hS : 0 ≤ ∑ e ∈ E, c e * l e := sum_nonneg hcl
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine ⟨∅, ⟨empty_subset _, fun i => i.elim0⟩, ?_⟩
    rw [sum_empty]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by have : (0:ℝ) ≤ Nat.log 2 0 := Nat.cast_nonneg _; linarith))) hS
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.log 2 k + 1 := ⟨_, rfl⟩
  have hkd : k < 2^d := by rw [hd]; exact Nat.lt_pow_succ_log_self (by norm_num) k
  obtain ⟨S, hSs⟩ : ∃ S, S = E.filter fun e => l e < 1/8 := ⟨_, rfl⟩
  have sub : S ⊆ E := by rw [hSs]; exact filter_subset _ _
  obtain ⟨R, r1, r2⟩ := search S c l (prof E u l) (d := d) (by omega) (fun e he => hc e (sub he)) (fun e he => hl e (sub he))
    (fun e he => by rw [hSs] at he; exact (mem_filter.1 he).2) (prof_mono hl) (fun e he j => prof_step hl (sub he) j) d 0 k Set.univ (by omega)
    (fun v _ => ⟨by simp [prof], by rw [prof_last hk]; norm_num⟩)
  have hR : ∀ i, R (u i) = i + 1 := by
    intro i
    obtain ⟨a1, a2, a3, a4⟩ := r1 (u i) trivial
    have b1 : ¬ (R (u i) ≤ i) := fun h => by have := prof_low hF i h; linarith
    have b2 : ¬ ((i:ℕ) < R (u i) - 1) := fun h => by have := prof_high hF i h; linarith
    omega
  have hd2 : (d:ℝ) + 1 = Nat.log 2 k + 2 := by rw [hd]; push_cast; ring
  have hlog : 1/4 ≤ Real.log ((d:ℝ)+1) := by
    have h1 : Real.log 2 ≤ Real.log ((d:ℝ)+1) := Real.log_le_log (by norm_num) (by have : (0:ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _; linarith)
    have := Real.log_two_gt_d9; linarith
  refine ⟨E.filter fun e => R e.2 < R e.1, ⟨filter_subset _ _, ?_⟩, ?_⟩
  · intro i j hij hr
    have : ∀ a b, Reach (E \ E.filter fun e => R e.2 < R e.1) a b → R a ≤ R b := by
      intro a b h
      induction h with
      | refl => exact le_rfl
      | tail _ h ih =>
        rw [mem_sdiff, mem_filter, not_and] at h
        exact ih.trans (not_lt.1 (h.2 h.1))
    have := this _ _ hr
    rw [hR, hR] at this
    have := Fin.lt_def.1 hij; omega
  · rw [← hd2, sum_filter]
    have hdr : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have e1 : (2 + 2 * (d:ℝ) / d) = 4 := by field_simp; norm_num
    rw [e1] at r2
    simp only [Set.mem_univ, true_and, if_true, and_self] at r2
    rw [hSs, sum_filter, sum_filter] at r2
    have : ∑ e ∈ E, (if R e.2 < R e.1 then c e else 0) ≤ ∑ e ∈ E, (if l e < 1/8 then (if R e.2 < R e.1 then c e else 0) else 0) + ∑ e ∈ E, (if l e < 1/8 then 0 else 32 * Real.log ((d:ℝ)+1) * (c e * l e)) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      have h4 := hc e he
      have h5 : 0 ≤ 32 * Real.log ((d:ℝ)+1) * (c e * l e) := mul_nonneg (by linarith) (hcl e he)
      by_cases h2 : l e < 1/8
      · rw [if_pos h2, if_pos h2, add_zero]
      · rw [if_neg h2, if_neg h2, zero_add]
        have h3 : 1/8 ≤ l e := not_lt.1 h2
        have h6 : c e * 1 ≤ c e * (32 * Real.log ((d:ℝ)+1) * l e) := mul_le_mul_of_nonneg_left (by nlinarith) h4
        split_ifs
        · linarith
        · linarith
    refine this.trans ((add_le_add r2 le_rfl).trans (le_of_eq ?_))
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
end CyclicFeedback
