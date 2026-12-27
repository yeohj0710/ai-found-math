import OrderedCuts.Skew
import OrderedCuts.UndirectedLower

/-! The three gaps, stated for the values of the linear program and the cheapest cut. -/

open Finset
set_option linter.all false
open scoped Classical
namespace OrderedCuts
section
variable {ι : Type*} {E : Finset ι} {c : ι → ℝ} {Feas : (ι → ℝ) → Prop} {Cut : Finset ι → Prop}
lemma opt_le_lp {K : ℝ} (hK : 0 < K) (hc : ∀ e ∈ E, 0 ≤ c e) (hD : ∀ D, Cut D → D ⊆ E) (hF : ∃ l, Feas l)
    (h : ∀ l, Feas l → ∃ D, Cut D ∧ ∑ e ∈ D, c e ≤ K * ∑ e ∈ E, c e * l e) : OPTval c Cut ≤ K * LPval E c Feas := by
  rw [← div_le_iff₀' hK]
  obtain ⟨l0, hl0⟩ := hF
  refine le_csInf ⟨_, l0, hl0, rfl⟩ ?_
  rintro x ⟨l, hl, rfl⟩
  rw [div_le_iff₀' hK]
  obtain ⟨D, h1, h2⟩ := h l hl
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨D, h1, rfl⟩) h2
  rintro x ⟨D', h3, rfl⟩
  exact sum_nonneg fun e he => hc e (hD D' h3 he)
lemma lp_le_opt {a : ℝ} (ha : 0 ≤ a) (hc : ∀ e ∈ E, 0 ≤ c e) (hF : ∀ l, Feas l → ∀ e ∈ E, 0 ≤ l e) {l : ι → ℝ} (hl : Feas l) (hD : ∃ D, Cut D)
    (h : ∀ D, Cut D → a * ∑ e ∈ E, c e * l e ≤ ∑ e ∈ D, c e) : a * LPval E c Feas ≤ OPTval c Cut := by
  obtain ⟨D0, h0⟩ := hD
  refine le_csInf ⟨_, D0, h0, rfl⟩ ?_
  rintro x ⟨D, h1, rfl⟩
  refine le_trans (mul_le_mul_of_nonneg_left (csInf_le ⟨0, ?_⟩ ⟨l, hl, rfl⟩) ha) (h D h1)
  rintro x ⟨l', h3, rfl⟩
  exact sum_nonneg fun e he => mul_nonneg (hc e he) (hF l' h3 e he)
lemma opt_pos (hE : ∀ e ∈ E, 0 < c e) (hD : ∀ D, Cut D → D ⊆ E) (hD0 : ∃ D, Cut D) (h : ∀ D, Cut D → 0 < ∑ e ∈ D, c e) : 0 < OPTval c Cut := by
  -- finitely many cuts, so the infimum is attained
  obtain ⟨D0, h0⟩ := hD0
  have hn : (E.powerset.filter Cut).Nonempty := ⟨D0, mem_filter.2 ⟨mem_powerset.2 (hD _ h0), h0⟩⟩
  obtain ⟨D, h1, h2⟩ := exists_min_image _ (fun D => ∑ e ∈ D, c e) hn
  refine (h D (mem_filter.1 h1).2).trans_le (le_csInf ⟨_, D0, h0, rfl⟩ ?_)
  rintro x ⟨D', h3, rfl⟩
  exact h2 D' (mem_filter.2 ⟨mem_powerset.2 (hD _ h3), h3⟩)
end
/-! Length one everywhere is feasible, and deleting all edges is a cut, when the terminals are distinct. -/
section
variable {V : Type*}
lemma walk_one {E : Finset (V × V)} {x y : V} {r : ℝ} (h : Walk E (fun _ => 1) x y r) : 0 ≤ r ∧ (x = y ∨ 1 ≤ r) := by
  induction h with
  | nil => exact ⟨le_rfl, Or.inl rfl⟩
  | step _ _ ih => exact ⟨by linarith [ih.1], Or.inr (by linarith [ih.1])⟩
lemma uwalk_one {E : Finset (Sym2 V)} {x y : V} {r : ℝ} (h : UWalk E (fun _ => 1) x y r) : 0 ≤ r ∧ (x = y ∨ 1 ≤ r) := by
  induction h with
  | nil => exact ⟨le_rfl, Or.inl rfl⟩
  | step _ _ ih => exact ⟨by linarith [ih.1], Or.inr (by linarith [ih.1])⟩
lemma reach_empty {E : Finset (V × V)} {x y : V} (h : Reach (E \ E) x y) : x = y := by
  induction h with
  | refl => rfl
  | tail _ h _ => simp at h
lemma ureach_empty {E : Finset (Sym2 V)} {x y : V} (h : UReach (E \ E) x y) : x = y := by
  induction h with
  | refl => rfl
  | tail _ h _ => simp at h
end
lemma loglog_pos {k : ℕ} (hk : 21 ≤ k) : 0 < Real.log (Real.log k) := by
  have kr : (21:ℝ) ≤ k := by exact_mod_cast hk
  refine Real.log_pos ?_
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9; linarith
lemma upper_const {k : ℕ} (hk : 21 ≤ k) : 32 * Real.log (Nat.log 2 (k+1) + 2) ≤ 64 * Real.log (Real.log k) := by
  have kr : (21:ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (3:ℝ) ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h2 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    calc Real.exp 3 = (Real.exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286^3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 3
      _ ≤ 21 := by norm_num
      _ ≤ k := kr
  have h4 : (Nat.log 2 (k+1) : ℝ) * Real.log 2 ≤ Real.log k + 0.1 := by
    have e1 : (Nat.log 2 (k+1) : ℝ) * Real.log 2 ≤ Real.log ((k+1:ℕ):ℝ) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have e2 : Real.log ((k+1:ℕ):ℝ) = Real.log k + Real.log (1 + 1/k) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; push_cast; field_simp
    have e3 : Real.log (1 + 1/(k:ℝ)) ≤ 1/k := by have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1/k by positivity); linarith
    have e4 : (1:ℝ)/k ≤ 0.1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have h5 : (Nat.log 2 (k+1) : ℝ) + 2 ≤ (Real.log k)^2 := by
    have := Real.log_two_gt_d9
    have h0 : (0:ℝ) ≤ Nat.log 2 (k+1) := Nat.cast_nonneg _
    nlinarith
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_pow] at h6
  push_cast at h6; linarith
/-! ### Upper bounds -/
theorem linear_up {V : Type*} {k : ℕ} (hk : 21 ≤ k) (E : Finset (V × V)) (u : Fin k → V) (c : V × V → ℝ) (hu : Function.Injective u) (hc : ∀ e ∈ E, 0 ≤ c e) :
    OPTval c (IsCut E u) ≤ 64 * Real.log (Real.log k) * LPval E c (Feasible E u) := by
  have ll := loglog_pos hk
  refine opt_le_lp (by linarith) hc (fun D hD => hD.1) ⟨fun _ => 1, fun _ _ => zero_le_one, fun i j hij r h => ?_⟩ fun l hl => linear_cut_upper' hk E u c l hc hl
  exact (walk_one h).2.resolve_left fun h1 => hij.ne' (hu h1)
lemma st_ne {V : Type*} {k : ℕ} {s t : Fin k → V} (h : Function.Injective (Sum.elim s t)) (i j : Fin k) : s i ≠ t j := by
  intro h1; have := @h (Sum.inl i) (Sum.inr j) h1; cases this
theorem skew_up {V : Type*} {k : ℕ} (hk : 21 ≤ k) (E : Finset (V × V)) (s t : Fin k → V) (c : V × V → ℝ) (hu : Function.Injective (Sum.elim s t)) (hc : ∀ e ∈ E, 0 ≤ c e) :
    OPTval c (IsSkewCut E s t) ≤ 64 * Real.log (Real.log k) * LPval E c (SkewFeasible E s t) := by
  have ll := loglog_pos hk
  refine opt_le_lp (by linarith) hc (fun D hD => hD.1) ⟨fun _ => 1, fun _ _ => zero_le_one, fun i j hij r h => ?_⟩ fun l hl => ?_
  · exact (walk_one h).2.resolve_left (st_ne hu i j)
  · obtain ⟨D, h1, h2⟩ := skew_upper E s t c l hc hl
    exact ⟨D, h1, h2.trans (mul_le_mul_of_nonneg_right (upper_const hk) (sum_nonneg fun e he => mul_nonneg (hc e he) (hl.1 e he)))⟩
theorem uskew_up {V : Type*} {k : ℕ} (E : Finset (Sym2 V)) (s t : Fin k → V) (c : Sym2 V → ℝ) (hu : Function.Injective (Sum.elim s t)) (hc : ∀ e ∈ E, 0 ≤ c e) :
    OPTval c (IsUSkewCut E s t) ≤ 1200 * 2^(lst k) * LPval E c (USkewFeasible E s t) := by
  refine opt_le_lp (by positivity) hc (fun D hD => hD.1) ⟨fun _ => 1, fun _ _ => zero_le_one, fun i j hij r h => ?_⟩ fun l hl => uskew_upper E s t c l hc hl
  exact (uwalk_one h).2.resolve_left (st_ne hu i j)
/-! ### Lower bounds -/
theorem linear_low {k : ℕ} (hk : max 21 (KK 1) ≤ k) : ∃ (V : Type) (E : Finset (V × V)) (u : Fin k → V) (c : V × V → ℝ), Function.Injective u ∧ (∀ e ∈ E, 0 < c e) ∧
    0 < LPval E c (Feasible E u) ∧ Real.log (Real.log k) / 36 * LPval E c (Feasible E u) ≤ OPTval c (IsCut E u) := by
  have k1 : 21 ≤ k := (le_max_left _ _).trans hk
  have ll := loglog_pos k1
  obtain ⟨d, E, u, c, l, hu, hc, hF, h⟩ := linear_cut_lower ((le_max_right _ _).trans hk)
  have hD : ∃ D, IsCut E u D := ⟨E, Subset.rfl, fun i j hij hr => hij.ne' (hu (reach_empty hr))⟩
  have p := opt_pos hc (fun D hD => hD.1) hD fun D hD => (h D hD).1
  have q := linear_up k1 E u c hu fun e he => (hc e he).le
  refine ⟨_, E, u, c, hu, hc, ?_, lp_le_opt (by positivity) (fun e he => (hc e he).le) (fun l hl => hl.1) hF hD fun D hD => (h D hD).2⟩
  by_contra hn
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 64 * Real.log (Real.log k) by linarith) (not_lt.1 hn)
  linarith
theorem skew_low {k : ℕ} (hk : max 21 (KK 1) ≤ k) : ∃ (V : Type) (E : Finset (V × V)) (s t : Fin k → V) (c : V × V → ℝ), Function.Injective (Sum.elim s t) ∧ (∀ e ∈ E, 0 < c e) ∧
    0 < LPval E c (SkewFeasible E s t) ∧ Real.log (Real.log k) / 36 * LPval E c (SkewFeasible E s t) ≤ OPTval c (IsSkewCut E s t) := by
  have k1 : 21 ≤ k := (le_max_left _ _).trans hk
  have ll := loglog_pos k1
  obtain ⟨V, E, s, t, c, l, hu, hc, hF, h⟩ := skew_lower ((le_max_right _ _).trans hk)
  have hD : ∃ D, IsSkewCut E s t D := ⟨E, Subset.rfl, fun i j hij hr => st_ne hu i j (reach_empty hr)⟩
  have p := opt_pos hc (fun D hD => hD.1) hD fun D hD => (h D hD).1
  have q := skew_up k1 E s t c hu fun e he => (hc e he).le
  refine ⟨V, E, s, t, c, hu, hc, ?_, lp_le_opt (by positivity) (fun e he => (hc e he).le) (fun l hl => hl.1) hF hD fun D hD => (h D hD).2⟩
  by_contra hn
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 64 * Real.log (Real.log k) by linarith) (not_lt.1 hn)
  linarith
theorem uskew_low {k : ℕ} (hk : TT 4 < k) : ∃ (V : Type) (E : Finset (Sym2 V)) (s t : Fin k → V) (c : Sym2 V → ℝ), Function.Injective (Sum.elim s t) ∧ (∀ e ∈ E, 0 < c e) ∧
    0 < LPval E c (USkewFeasible E s t) ∧ 2^(lst k) / 64 * LPval E c (USkewFeasible E s t) ≤ OPTval c (IsUSkewCut E s t) := by
  obtain ⟨V, E, s, t, c, l, hu, hc, hF, h⟩ := uskew_lower hk
  have hD : ∃ D, IsUSkewCut E s t D := ⟨E, Subset.rfl, fun i j hij hr => st_ne hu i j (ureach_empty hr)⟩
  have p := opt_pos hc (fun D hD => hD.1) hD fun D hD => (h D hD).1
  have q := uskew_up E s t c hu fun e he => (hc e he).le
  refine ⟨V, E, s, t, c, hu, hc, ?_, lp_le_opt (by positivity) (fun e he => (hc e he).le) (fun l hl => hl.1) hF hD fun D hD => (h D hD).2⟩
  by_contra hn
  have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 1200 * 2^(lst k) by positivity) (not_lt.1 hn)
  linarith
end OrderedCuts
