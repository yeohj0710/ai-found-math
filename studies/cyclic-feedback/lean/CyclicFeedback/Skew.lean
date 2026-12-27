import CyclicFeedback.Logs

/-! Cut for sources and sinks in order. -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
section
variable {V : Type*} {k : ℕ} {E : Finset (V × V)} {s t : Fin k → V} {l : V × V → ℝ}
/-- profile with one more label -/
noncomputable def prof2 (E : Finset (V × V)) (s : Fin k → V) (l : V × V → ℝ) (j : ℕ) (v : V) : ℝ := if j = 0 then 0 else sInf (dset E s l (j-1) v)
lemma prof2_mono (hl : ∀ e ∈ E, 0 ≤ l e) (v : V) : Monotone fun j => prof2 E s l j v := by
  intro a b hab
  simp only [prof2]
  by_cases h : a = 0
  · rw [if_pos h]; split_ifs
    · exact le_rfl
    · exact dset_nonneg hl _ v
  · rw [if_neg h, if_neg (by omega)]
    refine csInf_le_csInf (dset_bdd hl _ v) (dset_ne _ v) ?_
    rintro r (h | ⟨i, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, by omega, h⟩
lemma prof2_step (hl : ∀ e ∈ E, 0 ≤ l e) {e : V × V} (he : e ∈ E) (j : ℕ) : prof2 E s l j e.2 ≤ prof2 E s l j e.1 + l e := by
  have h0 := hl e he
  simp only [prof2]
  split_ifs with h
  · linarith
  · rw [← sub_le_iff_le_add]
    refine le_csInf (dset_ne _ e.1) ?_
    rintro r (h | ⟨i, hi, h⟩)
    · have : sInf (dset E s l (j-1) e.2) ≤ 1 := csInf_le (dset_bdd hl _ _) (Or.inl rfl)
      rw [h]; linarith
    · have : sInf (dset E s l (j-1) e.2) ≤ r + l e := csInf_le (dset_bdd hl _ _) (Or.inr ⟨i, hi, h.step he⟩)
      linarith
lemma prof2_last (v : V) : prof2 E s l (k+1) v = 1 := by
  have : dset E s l (k+1-1) v = {1} := by
    ext r; constructor
    · rintro (h | ⟨i, hi, _⟩)
      · exact h
      · have := i.2; omega
    · intro h; exact Or.inl h
  rw [prof2, if_neg (by omega), this, csInf_singleton]
end
/-- **Upper bound for directed skew multicut.** -/
theorem skew_upper {V : Type*} {k : ℕ} (E : Finset (V × V)) (s t : Fin k → V) (c l : V × V → ℝ) (hc : ∀ e ∈ E, 0 ≤ c e) (hF : SkewFeasible E s t l) :
    ∃ D, IsSkewCut E s t D ∧ ∑ e ∈ D, c e ≤ 32 * Real.log (Nat.log 2 (k+1) + 2) * ∑ e ∈ E, c e * l e := by
  have hl := hF.1
  have hcl : ∀ e ∈ E, 0 ≤ c e * l e := fun e he => mul_nonneg (hc e he) (hl e he)
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.log 2 (k+1) + 1 := ⟨_, rfl⟩
  have hkd : k+1 < 2^d := by rw [hd]; exact Nat.lt_pow_succ_log_self (by norm_num) (k+1)
  obtain ⟨S, hSs⟩ : ∃ S, S = E.filter fun e => l e < 1/8 := ⟨_, rfl⟩
  have sub : S ⊆ E := by rw [hSs]; exact filter_subset _ _
  obtain ⟨R, r1, r2⟩ := search S c l (prof2 E s l) (d := d) (by omega) (fun e he => hc e (sub he)) (fun e he => hl e (sub he))
    (fun e he => by rw [hSs] at he; exact (mem_filter.1 he).2) (prof2_mono hl) (fun e he j => prof2_step hl (sub he) j) d 0 (k+1) Set.univ (by omega)
    (fun v _ => ⟨by simp [prof2], by rw [prof2_last]; norm_num⟩)
  have hRs : ∀ i : Fin k, (i:ℕ) + 2 ≤ R (s i) := by
    intro i
    obtain ⟨a1, a2, a3, a4⟩ := r1 (s i) trivial
    by_contra hc'
    have : prof2 E s l (R (s i)) (s i) ≤ 0 := by
      rw [prof2, if_neg (by omega)]
      exact csInf_le (dset_bdd hl _ _) (Or.inr ⟨i, by omega, Walk.nil⟩)
    linarith
  have hRt : ∀ j : Fin k, R (t j) ≤ j + 1 := by
    intro j
    obtain ⟨a1, a2, a3, a4⟩ := r1 (t j) trivial
    by_contra hc'
    have : 1 ≤ prof2 E s l (R (t j) - 1) (t j) := by
      rw [prof2, if_neg (by omega)]
      refine le_csInf (dset_ne _ _) ?_
      rintro r (h' | ⟨a, ha, h'⟩)
      · rw [h']
      · exact hF.2 a j (Fin.le_def.2 (by omega)) r h'
    linarith
  have hd2 : (d:ℝ) + 1 = Nat.log 2 (k+1) + 2 := by rw [hd]; push_cast; ring
  have hlog : 1/4 ≤ Real.log ((d:ℝ)+1) := by
    have h1 : Real.log 2 ≤ Real.log ((d:ℝ)+1) := Real.log_le_log (by norm_num) (by have : (0:ℝ) ≤ Nat.log 2 (k+1) := Nat.cast_nonneg _; linarith)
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
    have := hRs i; have := hRt j
    have := Fin.le_def.1 hij; omega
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

section lower
variable {V : Type*} {k : ℕ}
/-- hang a source `s i` before `u (i+1)` and a sink `t i` behind `u i` -/
noncomputable def hang (E : Finset (V × V)) (u : Fin (k+1) → V) : Finset ((V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k)) :=
  E.image (fun e => (Sum.inl e.1, Sum.inl e.2)) ∪ univ.image (fun i : Fin k => (Sum.inr (Sum.inl i), Sum.inl (u i.succ))) ∪ univ.image (fun i : Fin k => (Sum.inl (u i.castSucc), Sum.inr (Sum.inr i)))
/-- extend a function on arcs by a constant -/
def ext (f : V × V → ℝ) (a : ℝ) : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k) → ℝ
  | (Sum.inl x, Sum.inl y) => f (x, y)
  | _ => a
lemma mem_hang {E : Finset (V × V)} {u : Fin (k+1) → V} {e : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k)} : e ∈ hang E u ↔
    (∃ x y, (x, y) ∈ E ∧ e = (Sum.inl x, Sum.inl y)) ∨ (∃ i, e = (Sum.inr (Sum.inl i), Sum.inl (u i.succ))) ∨ ∃ i, e = (Sum.inl (u i.castSucc), Sum.inr (Sum.inr i)) := by
  unfold hang
  rw [mem_union, mem_union, mem_image, mem_image, mem_image, or_assoc]
  refine or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.1, a.2, ha, rfl⟩
  · rintro ⟨x, y, h, rfl⟩; exact ⟨(x, y), h, rfl⟩
  · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, mem_univ _, rfl⟩
  · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, mem_univ _, rfl⟩
lemma hang_walk {E : Finset (V × V)} {u : Fin (k+1) → V} {l : V × V → ℝ} {i : Fin k} {v : V ⊕ Fin k ⊕ Fin k} {r : ℝ}
    (h : Walk (hang E u) (ext l 0) (Sum.inr (Sum.inl i)) v r) :
    (v = Sum.inr (Sum.inl i) ∧ r = 0) ∨ (∃ w, v = Sum.inl w ∧ Walk E l (u i.succ) w r) ∨ ∃ j : Fin k, v = Sum.inr (Sum.inr j) ∧ Walk E l (u i.succ) (u j.castSucc) r := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @step v w r _ he ih =>
    rcases mem_hang.1 he with ⟨x, y, h1, h2⟩ | ⟨a, h2⟩ | ⟨a, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rcases ih with ⟨h3, _⟩ | ⟨w, h3, h4⟩ | ⟨j, h3, _⟩
      · cases h3
      · cases h3; exact Or.inr (Or.inl ⟨y, rfl, h4.step h1⟩)
      · cases h3
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rcases ih with ⟨h3, h4⟩ | ⟨w, h3, h4⟩ | ⟨j, h3, _⟩
      · cases h3; rw [h4]; exact Or.inr (Or.inl ⟨_, rfl, by simp only [ext, add_zero]; exact Walk.nil⟩)
      · cases h3
      · cases h3
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rcases ih with ⟨h3, _⟩ | ⟨w, h3, h4⟩ | ⟨j, h3, _⟩
      · cases h3
      · cases h3; exact Or.inr (Or.inr ⟨a, rfl, by simp only [ext, add_zero]; exact h4⟩)
      · cases h3
theorem hang_feasible {E : Finset (V × V)} {u : Fin (k+1) → V} {l : V × V → ℝ} (h : Feasible E u l) :
    SkewFeasible (hang E u) (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i)) (ext l 0) := by
  refine ⟨fun e he => ?_, fun i j hij r hw => ?_⟩
  · rcases mem_hang.1 he with ⟨x, y, h1, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact h.1 _ h1
    · exact le_rfl
    · exact le_rfl
  · rcases hang_walk hw with ⟨h1, _⟩ | ⟨w, h1, _⟩ | ⟨a, h1, h2⟩
    · cases h1
    · cases h1
    · cases h1
      refine h.2 _ _ ?_ r h2
      rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; have := Fin.le_def.1 hij; omega
theorem hang_pos {E : Finset (V × V)} {u : Fin (k+1) → V} {c : V × V → ℝ} (h : ∀ e ∈ E, 0 < c e) : ∀ e ∈ hang E u, 0 < ext c 1 e := by
  intro e he
  rcases mem_hang.1 he with ⟨x, y, h1, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact h _ h1
  · exact one_pos
  · exact one_pos
theorem hang_lp {E : Finset (V × V)} {u : Fin (k+1) → V} {c l : V × V → ℝ} : ∑ e ∈ hang E u, ext c 1 e * ext l 0 e = ∑ e ∈ E, c e * l e := by
  symm
  refine sum_of_injOn (fun e => (Sum.inl e.1, Sum.inl e.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h; simp only [Prod.mk.injEq, Sum.inl.injEq] at h ⊢; exact h
  · intro e he; exact mem_hang.2 (Or.inl ⟨e.1, e.2, he, rfl⟩)
  · intro e he hn
    rcases mem_hang.1 he with ⟨x, y, h1, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact absurd ⟨(x, y), h1, rfl⟩ hn
    · simp [ext]
    · simp [ext]
  · intro e _; rfl
theorem hang_cut {E : Finset (V × V)} {u : Fin (k+1) → V} {c : V × V → ℝ} (hc : ∀ e ∈ E, 0 < c e) (h : ∀ D, IsCut E u D → 1/2 ≤ ∑ e ∈ D, c e)
    {D : Finset ((V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k))} (hD : IsSkewCut (hang E u) (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i)) D) : 1/2 ≤ ∑ e ∈ D, ext c 1 e := by
  have hnn : ∀ e ∈ D, 0 ≤ ext c 1 e := fun e he => (hang_pos hc e (hD.1 he)).le
  by_cases h1 : ∃ i : Fin k, ((Sum.inr (Sum.inl i), Sum.inl (u i.succ)) : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k)) ∈ D
  · obtain ⟨i, hi⟩ := h1
    have : (1:ℝ) ≤ _ := single_le_sum hnn hi
    linarith
  by_cases h2 : ∃ i : Fin k, ((Sum.inl (u i.castSucc), Sum.inr (Sum.inr i)) : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k)) ∈ D
  · obtain ⟨i, hi⟩ := h2
    have : (1:ℝ) ≤ _ := single_le_sum hnn hi
    linarith
  push Not at h1 h2
  have cut : IsCut E u (E.filter fun e => ((Sum.inl e.1, Sum.inl e.2) : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k)) ∈ D) := by
    refine ⟨filter_subset _ _, fun i j hij hr => ?_⟩
    have lift : ∀ a b, Reach (E \ E.filter fun e => ((Sum.inl e.1, Sum.inl e.2) : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k)) ∈ D) a b → Reach (hang E u \ D) (Sum.inl a) (Sum.inl b) := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih =>
        rw [mem_sdiff, mem_filter, not_and] at h
        exact ih.tail (mem_sdiff.2 ⟨mem_hang.2 (Or.inl ⟨_, _, h.1, rfl⟩), h.2 h.1⟩)
    have hij' := Fin.lt_def.1 hij
    have hi := i.2
    obtain ⟨a, rfl⟩ : ∃ a : Fin k, i = a.succ := ⟨⟨i-1, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin k, j = b.castSucc := ⟨⟨j, by omega⟩, Fin.ext rfl⟩
    refine hD.2 a b (Fin.le_def.2 (by simp only [Fin.val_succ, Fin.val_castSucc] at hij'; omega)) ?_
    have e1 : ((Sum.inr (Sum.inl a), Sum.inl (u a.succ)) : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k)) ∈ hang E u \ D := mem_sdiff.2 ⟨mem_hang.2 (Or.inr (Or.inl ⟨a, rfl⟩)), h1 a⟩
    have e2 : ((Sum.inl (u b.castSucc), Sum.inr (Sum.inr b)) : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k)) ∈ hang E u \ D := mem_sdiff.2 ⟨mem_hang.2 (Or.inr (Or.inr ⟨b, rfl⟩)), h2 b⟩
    have path : Reach (hang E u \ D) (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b)) := Relation.ReflTransGen.tail (Relation.ReflTransGen.head e1 (lift _ _ hr)) e2
    convert path
  refine (h _ cut).trans ?_
  have : ∑ e ∈ (E.filter fun e => ((Sum.inl e.1, Sum.inl e.2) : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k)) ∈ D), c e =
      ∑ e ∈ (E.filter fun e => ((Sum.inl e.1, Sum.inl e.2) : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k)) ∈ D).image (fun e => ((Sum.inl e.1, Sum.inl e.2) : (V ⊕ Fin k ⊕ Fin k) × (V ⊕ Fin k ⊕ Fin k))), ext c 1 e := by
    rw [sum_image]
    · rfl
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h; simp only [Prod.mk.injEq, Sum.inl.injEq] at h ⊢; exact h
  rw [this]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun e he _ => hnn e he
  intro e he
  rw [mem_image] at he
  obtain ⟨a, ha, rfl⟩ := he
  exact (mem_filter.1 ha).2
end lower
/-- **Lower bound for directed skew multicut**: `2k` distinct terminals, positive costs. -/
theorem skew_lower {k : ℕ} (hk : KK 1 ≤ k) : ∃ (V : Type) (E : Finset (V × V)) (s t : Fin k → V) (c l : V × V → ℝ),
    Function.Injective (Sum.elim s t) ∧ (∀ e ∈ E, 0 < c e) ∧ SkewFeasible E s t l ∧ ∀ D, IsSkewCut E s t D → 0 < ∑ e ∈ D, c e ∧ Real.log (Real.log k) / 36 * ∑ e ∈ E, c e * l e ≤ ∑ e ∈ D, c e := by
  obtain ⟨d, hd1, hdk, hll⟩ := choose_d hk
  have hdr : (0:ℝ) < d := by exact_mod_cast hd1
  refine ⟨_, hang (EL d) (uL d (k+1)), fun i => Sum.inr (Sum.inl i), fun i => Sum.inr (Sum.inr i), ext (cL d) 1, ext (lL d) 0, ?_, hang_pos fun e he => cost_pos he,
    hang_feasible (feasible_L hd1 (k+1)), fun D hD => ?_⟩
  · rintro (a | a) (b | b) h
    · simp only [Sum.elim_inl, Sum.inr.injEq, Sum.inl.injEq] at h; rw [h]
    · simp at h
    · simp at h
    · simp only [Sum.elim_inr, Sum.inr.injEq] at h; rw [h]
  · have h1 := hang_cut (fun e he => cost_pos he) (fun D hD => cut_L hd1 (hdk.trans (Nat.le_succ k)) hD) hD
    refine ⟨by linarith, ?_⟩
    rw [hang_lp]
    have h2 := lp_L hd1
    have h0 : 0 ≤ ∑ e ∈ EL d, cL d e * lL d e := sum_nonneg fun e he => mul_nonneg (cost_pos he).le ((feasible_L hd1 k).1 e he)
    calc Real.log (Real.log k) / 36 * ∑ e ∈ EL d, cL d e * lL d e ≤ (d/2) * ∑ e ∈ EL d, cL d e * lL d e := mul_le_mul_of_nonneg_right (by linarith) h0
      _ ≤ (d/2) * (1/d) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1/2 := by field_simp
      _ ≤ _ := h1
end CyclicFeedback
