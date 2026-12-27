import OrderedCuts.Levels

/-! Upper bound for undirected skew multicut. -/

open Finset
set_option linter.all false
open scoped Classical
namespace OrderedCuts
variable {V : Type*}
lemma le_TT_lst (k : ℕ) : k ≤ TT (lst k) := Nat.find_spec (⟨k, (lt_TT k).le⟩ : ∃ h, k ≤ TT h)
lemma UWalk.nonneg {E : Finset (Sym2 V)} {l : Sym2 V → ℝ} (hl : ∀ e ∈ E, 0 ≤ l e) {u v : V} {r : ℝ} (h : UWalk E l u v r) : 0 ≤ r := by
  induction h with
  | nil => exact le_rfl
  | step _ he ih => have := hl _ he; linarith
section
variable {k : ℕ} {E : Finset (Sym2 V)} {s t : Fin k → V} {l : Sym2 V → ℝ}
def uset (E : Finset (Sym2 V)) (s : Fin k → V) (l : Sym2 V → ℝ) (j : ℕ) (v : V) : Set ℝ := {r | r = 1 ∨ ∃ i : Fin k, j ≤ i ∧ UWalk E l (s i) v r}
noncomputable def uprof (E : Finset (Sym2 V)) (s : Fin k → V) (l : Sym2 V → ℝ) (v : V) (j : ℕ) : ℝ := if j = 0 then 0 else sInf (uset E s l (j-1) v)
lemma uset_bdd (hl : ∀ e ∈ E, 0 ≤ l e) (j : ℕ) (v : V) : BddBelow (uset E s l j v) := by
  refine ⟨0, ?_⟩
  rintro r (h | ⟨i, _, h⟩)
  · rw [h]; norm_num
  · exact h.nonneg hl
lemma uset_ne (j : ℕ) (v : V) : (uset E s l j v).Nonempty := ⟨1, Or.inl rfl⟩
lemma uset_nonneg (hl : ∀ e ∈ E, 0 ≤ l e) (j : ℕ) (v : V) : 0 ≤ sInf (uset E s l j v) := by
  refine le_csInf (uset_ne j v) ?_
  rintro r (h | ⟨i, _, h⟩)
  · rw [h]; norm_num
  · exact h.nonneg hl
lemma uprof_late {j : ℕ} (hj : k < j) (v : V) : uprof E s l v j = 1 := by
  have : uset E s l (j-1) v = {1} := by
    ext r; constructor
    · rintro (h | ⟨i, hi, _⟩)
      · exact h
      · have := i.2; omega
    · intro h; exact Or.inl h
  rw [uprof, if_neg (by omega), this, csInf_singleton]
lemma uprof_prof (hl : ∀ e ∈ E, 0 ≤ l e) {M : ℕ} (hM : k < M) (v : V) : Prof M (uprof E s l v) where
  mono := by
    intro a b hab
    simp only [uprof]
    by_cases h : a = 0
    · rw [if_pos h]; split_ifs
      · exact le_rfl
      · exact uset_nonneg hl _ v
    · rw [if_neg h, if_neg (by omega)]
      refine csInf_le_csInf (uset_bdd hl _ v) (uset_ne _ v) ?_
      rintro r (h | ⟨i, hi, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
  zero := by simp [uprof]
  one := uprof_late hM v
lemma uprof_step (hl : ∀ e ∈ E, 0 ≤ l e) {v w : V} (he : s(v, w) ∈ E) (j : ℕ) : uprof E s l w j ≤ uprof E s l v j + l s(v, w) := by
  have h0 := hl _ he
  simp only [uprof]
  split_ifs with h
  · linarith
  · rw [← sub_le_iff_le_add]
    refine le_csInf (uset_ne _ v) ?_
    rintro r (h | ⟨i, hi, h⟩)
    · have : sInf (uset E s l (j-1) w) ≤ 1 := csInf_le (uset_bdd hl _ _) (Or.inl rfl)
      rw [h]; linarith
    · have : sInf (uset E s l (j-1) w) ≤ r + l s(v, w) := csInf_le (uset_bdd hl _ _) (Or.inr ⟨i, hi, h.step he⟩)
      linarith
end
lemma out_eq (e : Sym2 V) : s(e.out.1, e.out.2) = e := Quot.out_eq e
/-- **Upper bound for undirected skew multicut.** -/
theorem uskew_upper {k : ℕ} (E : Finset (Sym2 V)) (s t : Fin k → V) (c l : Sym2 V → ℝ) (hc : ∀ e ∈ E, 0 ≤ c e) (hF : USkewFeasible E s t l) :
    ∃ D, IsUSkewCut E s t D ∧ ∑ e ∈ D, c e ≤ 1200 * 2^(lst k) * ∑ e ∈ E, c e * l e := by
  have hl := hF.1
  obtain ⟨h, hh⟩ : ∃ h, h = lst k + 1 := ⟨_, rfl⟩
  have hk : k < TT h := by rw [hh]; exact (le_TT_lst k).trans_lt (Nat.lt_two_pow_self)
  obtain ⟨R, r1, r2⟩ := levels E (fun e => e.out.1) (fun e => e.out.2) c hc h (by omega) (uprof E s l) l (uprof_prof hl hk) (fun e he j => by
    have he1 : s(e.out.1, e.out.2) ∈ E := by rw [out_eq]; exact he
    have he2 : s(e.out.2, e.out.1) ∈ E := by rw [Sym2.eq_swap]; exact he1
    have h1 := uprof_step (s := s) hl he1 j
    have h2 := uprof_step (s := s) hl he2 j
    rw [Sym2.eq_swap] at h2
    rw [out_eq] at h1 h2
    rw [abs_le]; constructor <;> linarith)
  have hRs : ∀ i : Fin k, (i:ℕ) + 2 ≤ R (s i) := by
    intro i
    by_contra hc'
    have p := (r1 (s i)).1
    have : uprof E s l (s i) (R (s i)) ≤ 0 := by
      rw [uprof]; split_ifs with h0
      · exact le_rfl
      · exact csInf_le (uset_bdd hl _ _) (Or.inr ⟨i, by omega, UWalk.nil⟩)
    linarith
  have hRt : ∀ j : Fin k, R (t j) ≤ j + 1 := by
    intro j
    by_contra hc'
    have p := (r1 (t j)).2
    have : 1 ≤ uprof E s l (t j) (R (t j) - 1) := by
      rw [uprof, if_neg (by omega)]
      refine le_csInf (uset_ne _ _) ?_
      rintro r (h' | ⟨a, ha, h'⟩)
      · rw [h']
      · exact hF.2 a j (Fin.le_def.2 (by omega)) r h'
    linarith
  refine ⟨E.filter fun e => R e.out.1 ≠ R e.out.2, ⟨filter_subset _ _, ?_⟩, ?_⟩
  · intro i j hij hr
    have : ∀ a b, UReach (E \ E.filter fun e => R e.out.1 ≠ R e.out.2) a b → R a = R b := by
      intro a b h
      induction h with
      | refl => rfl
      | @tail v w _ h ih =>
        rw [mem_sdiff, mem_filter, not_and, not_not] at h
        rw [ih]
        have h1 := h.2 h.1
        rcases Sym2.eq_iff.1 (out_eq s(v, w)) with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2, h3] at h1; exact h1
        · rw [h2, h3] at h1; exact h1.symm
    have := this _ _ hr
    have := hRs i; have := hRt j
    have := Fin.le_def.1 hij; omega
  · rw [sum_filter]
    have e1 : ∑ e ∈ E, (if R e.out.1 ≠ R e.out.2 then c e else 0) = ∑ e ∈ E, c e * (if R e.out.1 = R e.out.2 then 0 else 1) := by
      refine sum_congr rfl fun e _ => ?_
      by_cases h : R e.out.1 = R e.out.2 <;> simp [h]
    rw [e1]
    refine r2.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun e he => mul_nonneg (hc e he) (hl e he)))
    refine (Cst_le (by omega)).trans (le_of_eq ?_)
    rw [hh, pow_succ]; ring
end OrderedCuts
