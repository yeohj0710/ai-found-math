import DirectedDecomposition.Rounds

/-! Undirected graphs: with `k` colours the distances are at most `2 k (N^(1/k) + 1)`. -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp
section undirected
variable {V : Type} [Fintype V] {G : V → V → Prop}

/-- there is a walk with at most `n` steps -/
def Near (G : V → V → Prop) (n : ℕ) (u v : V) : Prop := ∃ m ≤ n, Walk G m u v
noncomputable def bl (G : V → V → Prop) (v : V) (r : ℕ) : Finset V := univ.filter fun w => Near G r v w
lemma mem_bl {v w : V} {r : ℕ} : w ∈ bl G v r ↔ Near G r v w := by unfold bl; simp
lemma Near.mono {n m : ℕ} {u v : V} (h : Near G n u v) (hnm : n ≤ m) : Near G m u v := by
  obtain ⟨a, h1, h2⟩ := h; exact ⟨a, h1.trans hnm, h2⟩
lemma bl_mono {v : V} {r s : ℕ} (h : r ≤ s) : bl G v r ⊆ bl G v s := fun w hw => mem_bl.2 ((mem_bl.1 hw).mono h)
lemma bl_step {v w x : V} {r : ℕ} (h : w ∈ bl G v r) (hG : G w x) : x ∈ bl G v (r+1) := by
  obtain ⟨m, h1, h2⟩ := mem_bl.1 h; exact mem_bl.2 ⟨m+1, by omega, h2.trans (Walk.single hG)⟩
lemma Walk.symm (hG : ∀ u v, G u v → G v u) {n : ℕ} {u v : V} (h : Walk G n u v) : Walk G n v u := by
  obtain ⟨c, h0, hn, hc⟩ := h
  refine ⟨fun i => c (n-i), by simpa using hn, by simpa using h0, fun i hi => hG _ _ ?_⟩
  have := hc (n-(i+1)) (by omega)
  rwa [show n - (i+1) + 1 = n - i by omega] at this
/-- one of `m` consecutive levels has few vertices of `S` -/
lemma level {S : Finset V} {v : V} {a m q : ℕ} (h : (S ∩ bl G v (a+m)).card < m * q) :
    ∃ r, a ≤ r ∧ r < a + m ∧ (S ∩ (bl G v (r+1) \ bl G v r)).card < q := by
  by_contra hc
  push Not at hc
  have key : ∀ j ≤ m, j * q ≤ (S ∩ bl G v (a+j)).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hc (a+j) (by omega) (by omega)
      have h3 : (S ∩ bl G v (a+j)).card + (S ∩ (bl G v (a+j+1) \ bl G v (a+j))).card ≤ (S ∩ bl G v (a+(j+1))).card := by
        rw [← card_union_of_disjoint]
        · refine card_le_card fun x hx => ?_
          rw [mem_union, mem_inter, mem_inter, mem_sdiff] at hx
          rw [mem_inter]
          rcases hx with hx | hx
          · exact ⟨hx.1, bl_mono (by omega) hx.2⟩
          · exact ⟨hx.1, hx.2.1⟩
        · rw [disjoint_left]; intro x h1 h2
          rw [mem_inter] at h1 h2; exact (mem_sdiff.1 h2.2).2 h1.2
      rw [Nat.succ_mul]; omega
  have := key m le_rfl; omega
/-- a walk that avoids a level stays on its side -/
lemma side (hG : ∀ u v, G u v → G v u) {S Y : Finset V} {v : V} {r : ℕ} (hY : S ∩ (bl G v (r+1) \ bl G v r) ⊆ Y) {n : ℕ} {c : ℕ → V}
    (hc : ∀ i ≤ n, c i ∈ S \ Y) (ha : ∀ i < n, G (c i) (c (i+1))) :
    (∀ i ≤ n, c i ∈ bl G v r) ∨ ∀ i ≤ n, c i ∉ bl G v (r+1) := by
  have no : ∀ i ≤ n, c i ∈ bl G v (r+1) → c i ∈ bl G v r := by
    intro i hi h; by_contra hb
    have h1 := mem_sdiff.1 (hc i hi)
    exact h1.2 (hY (mem_inter.2 ⟨h1.1, mem_sdiff.2 ⟨h, hb⟩⟩))
  by_cases h0 : c 0 ∈ bl G v r
  · left; intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih => intro hi; exact no _ hi (bl_step (ih (by omega)) (ha i (by omega)))
  · right; intro i
    induction i with
    | zero => intro hi h; exact h0 (no 0 hi h)
    | succ i ih => intro hi h; exact ih (by omega) (bl_step (no _ hi h) (hG _ _ (ha i (by omega))))
lemma close (hG : ∀ u v, G u v → G v u) {v x y : V} {r : ℕ} (hx : x ∈ bl G v r) (hy : y ∈ bl G v r) : Near G (2*r) x y := by
  obtain ⟨a, a1, a2⟩ := mem_bl.1 hx
  obtain ⟨b, b1, b2⟩ := mem_bl.1 hy
  exact ⟨a+b, by omega, (a2.symm hG).trans b2⟩
/-- the induction, with a bound for every ball -/
theorem undirected_local (hG : ∀ u v, G u v → G v u) (m : ℕ) : ∀ k, 1 ≤ k → ∀ S : Finset V, (∀ v, (S ∩ bl G v (k*m)).card < m^k) →
    ∃ col : V → Fin k, ∀ i u v, Reach G {w | w ∈ S ∧ col w = i} u v → Near G (2*(k*m)) u v := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro S hS
    refine ⟨fun _ => 0, fun i u v h => ?_⟩
    obtain ⟨n, c, c0, cn, h1, h2⟩ := h
    obtain ⟨r, _, r1, r2⟩ := level (G := G) (S := S) (v := u) (a := 0) (m := m) (q := 1) (by have := hS u; simpa using this)
    have e : S ∩ (bl G u (r+1) \ bl G u r) ⊆ ∅ := by rw [Nat.lt_one_iff, card_eq_zero] at r2; rw [r2]
    have h0 : u ∈ bl G u r := mem_bl.2 ⟨0, Nat.zero_le _, Walk.refl _⟩
    rcases side hG e (fun i hi => by simpa using (h1 i hi).1) h2 with h | h
    · have := h n le_rfl; rw [cn] at this
      exact (mem_bl.1 this).mono (by omega)
    · exact absurd (bl_mono (Nat.le_succ r) h0) (by have := h 0 (Nat.zero_le _); rwa [c0] at this)
  | succ k hk ih =>
    intro S hS
    obtain ⟨P, hP⟩ : ∃ P : Finset V → Prop, P = fun Y => Y ⊆ S ∧ ∀ u v, Reach G {w | w ∈ S \ Y} u v → Near G (2*((k+1)*m)) u v := ⟨_, rfl⟩
    have ne : (univ.filter P).Nonempty := by
      refine ⟨S, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [hP]; refine ⟨Subset.rfl, fun u v h => ?_⟩
      obtain ⟨n, c, _, _, h1, _⟩ := h
      exact absurd (h1 0 (Nat.zero_le _)) (by simp)
    obtain ⟨Y, hY, hmin⟩ := exists_min_image _ card ne
    have hY' := (mem_filter.1 hY).2
    rw [hP] at hY'; obtain ⟨YS, Yf⟩ := hY'
    have small : ∀ v, (Y ∩ bl G v (k*m)).card < m^k := by
      intro v
      obtain ⟨r, r0, r1, r2⟩ := level (G := G) (S := S) (v := v) (a := k*m) (m := m) (q := m^k)
        (by have := hS v; rwa [Nat.succ_mul, pow_succ, mul_comm (m^k)] at this)
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = (Y \ bl G v (r+1)) ∪ (S ∩ (bl G v (r+1) \ bl G v r)) := ⟨_, rfl⟩
      have PZ : P Z := by
        rw [hP, hZ]
        refine ⟨union_subset (sdiff_subset.trans YS) inter_subset_left, fun x y h => ?_⟩
        obtain ⟨n, c, c0, cn, h1, h2⟩ := h
        have h1' : ∀ i ≤ n, c i ∈ S \ ((Y \ bl G v (r+1)) ∪ (S ∩ (bl G v (r+1) \ bl G v r))) := h1
        rcases side hG subset_union_right h1' h2 with h | h
        · have a := h 0 (Nat.zero_le _); have b := h n le_rfl; rw [c0] at a; rw [cn] at b
          refine (close hG a b).mono ?_
          have := Nat.succ_mul k m; simp only [Nat.succ_eq_add_one] at this; omega
        · refine Yf x y ⟨n, c, c0, cn, fun i hi => ?_, h2⟩
          have h3 := mem_sdiff.1 (h1' i hi)
          exact mem_sdiff.2 ⟨h3.1, fun h4 => h3.2 (mem_union_left _ (mem_sdiff.2 ⟨h4, h i hi⟩))⟩
      have le := hmin Z (mem_filter.2 ⟨mem_univ _, PZ⟩)
      have c1 : Z.card ≤ (Y \ bl G v (r+1)).card + (S ∩ (bl G v (r+1) \ bl G v r)).card := by rw [hZ]; exact card_union_le _ _
      have c2 := card_sdiff_add_card_inter Y (bl G v (r+1))
      have c3 : (Y ∩ bl G v (k*m)).card ≤ (Y ∩ bl G v (r+1)).card := card_le_card (inter_subset_inter_left (bl_mono (by omega)))
      omega
    obtain ⟨col, hcol⟩ := ih Y small
    refine ⟨fun v => if v ∈ Y then (col v).succ else 0, fun i u v h => ?_⟩
    obtain ⟨n, c, c0, cn, h1, h2⟩ := h
    refine Fin.cases (fun h1 => ?_) (fun j h1 => ?_) i h1
    · refine Yf u v ⟨n, c, c0, cn, fun i hi => ?_, h2⟩
      obtain ⟨a, b⟩ := h1 i hi
      refine mem_sdiff.2 ⟨a, fun hy => ?_⟩
      simp only [if_pos hy] at b; exact Fin.succ_ne_zero _ b
    · refine (hcol j u v ⟨n, c, c0, cn, fun i hi => ?_, h2⟩).mono (by have := Nat.succ_mul k m; simp only [Nat.succ_eq_add_one] at this; omega)
      obtain ⟨a, b⟩ := h1 i hi
      by_cases hy : c i ∈ Y
      · simp only [if_pos hy] at b; exact ⟨hy, Fin.succ_injective _ b⟩
      · simp only [if_neg hy] at b; exact absurd b.symm (Fin.succ_ne_zero _)
end undirected
/-- **Undirected graphs.** The vertices can be coloured with `k` colours so that two vertices in one component of a colour class are at
distance at most `2 k (N^(1/k) + 1)` in the whole graph. The constant is linear in `k`. -/
theorem undirected (k : ℕ) (hk : 1 ≤ k) (V : Type) [Fintype V] (G : V → V → Prop) (hG : ∀ u v, G u v → G v u) :
    ∃ col : V → Fin k, ∀ i u v, Reach G {w | col w = i} u v → ∃ n : ℕ, (n:ℝ) ≤ 2 * k * ((Fintype.card V : ℝ) ^ (1 / (k:ℝ)) + 1) ∧ Walk G n u v := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (Fintype.card V : ℝ) ^ (1 / (k:ℝ)) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have k0 : (k:ℝ) ≠ 0 := by have : (1:ℝ) ≤ k := by exact_mod_cast hk
                            linarith
  have xk : x^k = Fintype.card V := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel k0, Real.rpow_one]
  have big : Fintype.card V < (⌊x⌋₊ + 1)^k := by
    have h1 : x < (⌊x⌋₊ + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one x
    have h2 := pow_lt_pow_left₀ h1 x0 (by omega : k ≠ 0)
    rw [xk] at h2; exact_mod_cast h2
  obtain ⟨col, h⟩ := undirected_local hG (⌊x⌋₊ + 1) k hk univ fun v => lt_of_le_of_lt (card_le_univ _) big
  refine ⟨col, fun i u v hr => ?_⟩
  obtain ⟨n, h1, h2⟩ := h i u v (by simpa using hr)
  refine ⟨n, ?_, h2⟩
  have h3 : (n:ℝ) ≤ ((2 * (k * (⌊x⌋₊ + 1)) : ℕ) : ℝ) := by exact_mod_cast h1
  have h4 := Nat.floor_le x0
  rw [← hx]; push_cast at h3
  have : (0:ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith
end Decomp
