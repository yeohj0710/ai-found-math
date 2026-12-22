import Grammar.Orders

/-! # Orders for all steps, and the cost of the long groups -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

theorem grp_congr {ρ : ℕ → List (α × ℕ) → ℕ} {j : ℕ} (h : ∀ i, i < j → ρ i = D.ρ i) {q : ℕ}
    (hq : q + 1 ≤ 2 * j + 1) (k : ℕ) : Grp (D.w ρ) q k = Grp D q k := by
  have e := H_congr h q (by omega)
  have e' := H_congr h (q + 1) hq
  have c : ∀ p, Cut (D.w ρ) q p ↔ Cut D q p := fun p => by unfold Cut; rw [e]
  have c' : ∀ a b, cuts (D.w ρ) q a b = cuts D q a b := fun a b => by
    ext p; rw [mem_cuts, mem_cuts, c]
  ext w
  unfold Grp Win
  simp only [Set.mem_setOf_eq, c, c', e, e']
  exact Iff.rfl

theorem w_w (D : Data α) (ρ ρ' : ℕ → List (α × ℕ) → ℕ) : (D.w ρ).w ρ' = D.w ρ' := rfl

theorem all_steps (hD : Scaled D) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (N J : ℕ) :
    ∃ ρ : ℕ → List (α × ℕ) → ℕ, ∀ j, j < J →
      ∑ k ∈ Icc 2 N, c k * ((Grp (D.w ρ) (2 * j + 1) k).ncard : ℝ) ≤
        ∑ k ∈ Icc 2 N, c k * (2 / (((k + 1) / 2).factorial : ℝ) *
          (Wset (D.w ρ) (2 * j + 1) k).ncard) := by
  induction J with
  | zero => exact ⟨D.ρ, fun j hj => absurd hj (by omega)⟩
  | succ J ih =>
    obtain ⟨ρ, h⟩ := ih
    obtain ⟨f, hf⟩ := one_step (D := D.w ρ) hD J c hc N
    have hs : ∀ i, i < J → Function.update ρ J f i = (D.w ρ).ρ i := fun i hi =>
      Function.update_of_ne hi.ne _ _
    refine ⟨Function.update ρ J f, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have h1 := h j hj
      have e1 : ∀ k, Grp (D.w (Function.update ρ J f)) (2 * j + 1) k = Grp (D.w ρ) (2 * j + 1) k :=
        fun k => grp_congr (D := D.w ρ) hs (by omega) k
      have e2 : ∀ k, Wset (D.w (Function.update ρ J f)) (2 * j + 1) k = Wset (D.w ρ) (2 * j + 1) k :=
        fun k => wset_congr (D := D.w ρ) hs (by omega) k
      simp only [e1, e2]
      exact h1
    · have e2 : ∀ k, Wset (D.w (Function.update ρ j f)) (2 * j + 1) k = Wset (D.w ρ) (2 * j + 1) k :=
        fun k => wset_congr (D := D.w ρ) hs le_rfl k
      simp only [e2]
      exact hf

/-- a convergent series -/
theorem series_bound (N : ℕ) :
    ∑ k ∈ Icc 2 N, (k:ℝ) ^ 3 * (2 / (((k + 1) / 2).factorial : ℝ) * (k + 1)) ≤ 4 * Real.exp 81 := by
  let g : ℕ → ℝ := fun m => 2 * (81 ^ m / (m.factorial : ℝ))
  have hg : ∀ m, 0 ≤ g m := fun m => by positivity
  have h1 : ∀ k ∈ Icc 2 N, (k:ℝ) ^ 3 * (2 / (((k + 1) / 2).factorial : ℝ) * (k + 1)) ≤ g ((k + 1) / 2) := by
    intro k _
    set m := (k + 1) / 2 with hm
    have e1 : k + 1 ≤ 3 ^ m := by
      have : 2 * m + 1 ≤ 3 ^ m := by
        clear_value m; clear hm
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ]; omega
      omega
    have e2 : (k:ℝ) + 1 ≤ 3 ^ m := by exact_mod_cast e1
    have e3 : (k:ℝ) ^ 3 * (k + 1) ≤ 81 ^ m := by
      calc (k:ℝ) ^ 3 * (k + 1) ≤ (3 ^ m) ^ 3 * 3 ^ m := by gcongr; linarith
        _ = 81 ^ m := by rw [← pow_succ, ← pow_mul, mul_comm m, pow_mul]; norm_num
    have e4 : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
    calc (k:ℝ) ^ 3 * (2 / (m.factorial : ℝ) * (k + 1)) = 2 * ((k:ℝ) ^ 3 * (k + 1) / m.factorial) := by ring
      _ ≤ g m := by simp only [g]; gcongr
  refine (sum_le_sum h1).trans ?_
  have h2 : ∑ k ∈ Icc 2 N, g ((k + 1) / 2) ≤ ∑ m ∈ range (N + 1), 2 * g m := by
    rw [← sum_fiberwise_of_maps_to (t := range (N + 1)) (g := fun k => (k + 1) / 2)
      (fun k hk => mem_range.2 (by have := mem_Icc.1 hk; omega))]
    refine sum_le_sum fun m _ => ?_
    rw [sum_congr rfl (g := fun _ => g m) fun k hk => by rw [(mem_filter.1 hk).2], sum_const,
      nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg m)
    have : ((Icc 2 N).filter fun k => (k + 1) / 2 = m) ⊆ Icc (2 * m - 1) (2 * m) := by
      intro k hk
      have h1 := (mem_filter.1 hk).2
      exact mem_Icc.2 (by omega)
    have h3 := card_le_card this
    rw [Nat.card_Icc] at h3
    exact_mod_cast (by omega : _ ≤ 2)
  refine h2.trans ?_
  have h3 := Real.sum_le_exp_of_nonneg (x := 81) (by norm_num) (N + 1)
  simp only [g]
  rw [← mul_sum, ← mul_sum]
  linarith

/-- the scale factor `M_j` -/
noncomputable def M (n : ℕ) (g : ℝ) (j : ℕ) : ℝ := min g (3 * n / ((3:ℝ) / 2) ^ j)

theorem wset_M (hD : Scaled D) {T : List α} (hT : Text D T) (h0 : T ≠ []) (q k : ℕ)
    (hs : ((3:ℝ) / 2) ^ (q / 2) ≤ 3 / 2 * D.n) :
    ((Wset D q k).ncard : ℝ) ≤ 600 * ((k + 1) * M D.n (gamma T) (q / 2)) := by
  have h1 := windows_gamma hD hT h0 q k
  have h2 := (windows_len hD q k).2
  unfold M
  rcases min_choice (gamma T : ℝ) (3 * D.n / ((3:ℝ) / 2) ^ (q / 2)) with h | h
  · rw [h]; exact h1
  · rw [h]
    have hp : (0:ℝ) < ((3:ℝ) / 2) ^ (q / 2) := by positivity
    have h3 : (1:ℝ) ≤ 3 / 2 * (D.n / ((3:ℝ) / 2) ^ (q / 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ hp]; linarith
    have h4 : (0:ℝ) ≤ k * (3 * D.n / ((3:ℝ) / 2) ^ (q / 2)) := by positivity
    have h5 : 3 * (D.n:ℝ) / ((3:ℝ) / 2) ^ (q / 2) = 3 * (D.n / ((3:ℝ) / 2) ^ (q / 2)) := by ring
    rw [h5] at h4 ⊢
    nlinarith

/-- the constant of the long groups -/
noncomputable def Kg : ℝ := 2400 * Real.exp 81

/-- Lemma 3.4 in the form needed: groups with more than `B` blocks, written directly -/
theorem long_groups (hD : Scaled D) {T : List α} (hT : Text D T) (h0 : T ≠ []) (J : ℕ)
    (hJ : ∀ j, j < J → ((3:ℝ) / 2) ^ j ≤ 3 / 2 * D.n) :
    ∃ ρ : ℕ → List (α × ℕ) → ℕ, ∀ B : ℝ, 0 < B → ∀ j, j < J →
      ∑ k ∈ (Icc 2 D.n).filter (fun k : ℕ => B < k),
        (k * B) * ((Grp (D.w ρ) (2 * j + 1) k).ncard : ℝ) ≤ Kg * M D.n (gamma T) j / B := by
  obtain ⟨ρ, h⟩ := all_steps hD (fun k => (k:ℝ) ^ 3) (fun k => by positivity) D.n J
  refine ⟨ρ, fun B hB j hj => ?_⟩
  have h1 := h j hj
  have hM : 0 ≤ M D.n (gamma T) j := le_min (by positivity) (by positivity)
  have e : (2 * j + 1) / 2 = j := by omega
  have h2 : ∑ k ∈ Icc 2 D.n, (k:ℝ) ^ 3 * (2 / (((k + 1) / 2).factorial : ℝ) *
      (Wset (D.w ρ) (2 * j + 1) k).ncard) ≤ Kg * M D.n (gamma T) j := by
    calc _ ≤ ∑ k ∈ Icc 2 D.n, (k:ℝ) ^ 3 * (2 / (((k + 1) / 2).factorial : ℝ) * (k + 1)) *
          (600 * M D.n (gamma T) j) := by
          refine sum_le_sum fun k _ => ?_
          have h3 := wset_M (D := D.w ρ) hD hT h0 (2 * j + 1) k (by rw [e]; exact hJ j hj)
          rw [e] at h3
          have h4 : (0:ℝ) ≤ (k:ℝ) ^ 3 * (2 / (((k + 1) / 2).factorial : ℝ)) := by positivity
          calc _ = (k:ℝ) ^ 3 * (2 / (((k + 1) / 2).factorial : ℝ)) *
                (Wset (D.w ρ) (2 * j + 1) k).ncard := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4
            _ = _ := by simp only [Data.w]; ring
      _ ≤ 4 * Real.exp 81 * (600 * M D.n (gamma T) j) := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (series_bound _) (by positivity)
      _ = _ := by unfold Kg; ring
  rw [le_div_iff₀ hB, sum_mul]
  refine le_trans ?_ (h1.trans h2)
  refine le_trans (sum_le_sum fun k hk => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun k _ _ => by positivity)
  have hk' : B < (k:ℝ) := (mem_filter.1 hk).2
  have h5 : (k:ℝ) * B * B ≤ (k:ℝ) ^ 3 := by
    have : B * B ≤ (k:ℝ) * k := mul_le_mul hk'.le hk'.le hB.le (by positivity)
    nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  calc _ = (k:ℝ) * B * B * ((Grp (D.w ρ) (2 * j + 1) k).ncard : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)

end Grammar.Parts
