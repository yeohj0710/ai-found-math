import Mathlib

/-! Median search and one threshold for all edges (section 7). -/

open Finset MeasureTheory intervalIntegral
set_option linter.all false
open scoped Classical
namespace OrderedCuts
/-- **One threshold for all edges.** -/
theorem avg {ι : Type*} (E : Finset ι) (c p q : ι → ℝ) (hc : ∀ e ∈ E, 0 ≤ c e) {A : ℝ} (hA : 0 < A) :
    ∃ θ, 0 < θ ∧ θ < A ∧ ∑ e ∈ E, c e * (if (θ ≤ p e ↔ θ ≤ q e) then 0 else 1) ≤ (∑ e ∈ E, c e * |p e - q e|) / A := by
  by_contra hcon
  push Not at hcon
  have key : ∀ p q : ℝ, IntervalIntegrable (fun θ : ℝ => if (θ ≤ p ↔ θ ≤ q) then (0:ℝ) else 1) volume 0 A ∧ ∫ θ in (0:ℝ)..A, (if (θ ≤ p ↔ θ ≤ q) then (0:ℝ) else 1) ≤ |p - q| := by
    intro p q
    have e : (fun θ : ℝ => if (θ ≤ p ↔ θ ≤ q) then (0:ℝ) else 1) = (Set.Ioc (min p q) (max p q)).indicator fun _ => 1 := by
      ext θ
      by_cases h : θ ∈ Set.Ioc (min p q) (max p q)
      · rw [Set.indicator_of_mem h, if_neg]
        rw [Set.mem_Ioc, min_lt_iff, le_max_iff] at h
        rintro ⟨h1, h2⟩
        rcases h with ⟨h3 | h3, h4 | h4⟩
        · linarith
        · have := h2 h4; linarith
        · have := h1 h4; linarith
        · linarith
      · rw [Set.indicator_of_notMem h, if_pos]
        rw [Set.mem_Ioc, not_and_or, not_lt, le_min_iff, not_le, max_lt_iff] at h
        rcases h with h | h
        · exact ⟨fun _ => h.2, fun _ => h.1⟩
        · exact ⟨fun h1 => by linarith [h.1], fun h1 => by linarith [h.2]⟩
    have hI : Integrable ((Set.Ioc (min p q) (max p q)).indicator fun _ => (1:ℝ)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
    rw [e]
    refine ⟨hI.intervalIntegrable, ?_⟩
    rw [integral_of_le hA.le]
    refine (setIntegral_le_integral hI (ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)).trans ?_
    rw [MeasureTheory.integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by simp)]
    rw [max_sub_min_eq_abs, abs_sub_comm]
  have hI : ∀ e ∈ E, IntervalIntegrable (fun θ : ℝ => c e * (if (θ ≤ p e ↔ θ ≤ q e) then (0:ℝ) else 1)) volume 0 A := fun e _ => (key _ _).1.const_mul _
  have h1 : ∫ θ in (0:ℝ)..A, ∑ e ∈ E, c e * (if (θ ≤ p e ↔ θ ≤ q e) then (0:ℝ) else 1) ≤ ∑ e ∈ E, c e * |p e - q e| := by
    rw [intervalIntegral.integral_finsetSum hI]
    refine sum_le_sum fun e he => ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (key _ _).2 (hc e he)
  have hI' : IntervalIntegrable (fun θ : ℝ => ∑ e ∈ E, c e * (if (θ ≤ p e ↔ θ ≤ q e) then (0:ℝ) else 1)) volume 0 A := by
    have := IntervalIntegrable.sum E hI
    convert this using 1
    ext a; simp only [Finset.sum_apply]
  have h2 : 0 < ∫ θ in (0:ℝ)..A, ((∑ e ∈ E, c e * (if (θ ≤ p e ↔ θ ≤ q e) then (0:ℝ) else 1)) - (∑ e ∈ E, c e * |p e - q e|) / A) := by
    refine intervalIntegral_pos_of_pos_on (hI'.sub intervalIntegrable_const) (fun θ h => ?_) hA
    have := hcon θ h.1 h.2; linarith
  rw [intervalIntegral.integral_sub hI' intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ hA.ne'] at h2
  linarith
/-! ### Median search -/
/-- the interval `(lo, hi]` after `j` bisections -/
noncomputable def SI (x : ℕ → ℝ) (M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, M)
  | j+1 => let s := SI x M j; let p := (s.1 + 1 + s.2) / 2; if 1/2 ≤ x p then (s.1, p) else (p, s.2)
/-- the split point -/
noncomputable def sp (x : ℕ → ℝ) (M j : ℕ) : ℕ := ((SI x M j).1 + 1 + (SI x M j).2) / 2
/-- the larger discarded tail -/
noncomputable def tt (x : ℕ → ℝ) (M j : ℕ) : ℝ := max (x (SI x M j).1) (1 - x (SI x M j).2)
/-- profiles on `1..M` -/
structure Prof (M : ℕ) (x : ℕ → ℝ) : Prop where
  mono : Monotone x
  zero : x 0 = 0
  one : x M = 1
section
variable {M : ℕ} {x y : ℕ → ℝ}
lemma SI_succ (j : ℕ) : SI x M (j+1) = if 1/2 ≤ x (sp x M j) then ((SI x M j).1, sp x M j) else (sp x M j, (SI x M j).2) := rfl
lemma SI_med (h : Prof M x) (j : ℕ) : x (SI x M j).1 < 1/2 ∧ 1/2 ≤ x (SI x M j).2 := by
  induction j with
  | zero => simp only [SI]; rw [h.zero, h.one]; norm_num
  | succ j ih =>
    rw [SI_succ]; split_ifs with h1
    · exact ⟨ih.1, h1⟩
    · exact ⟨not_le.1 h1, ih.2⟩
lemma SI_lt (h : Prof M x) (j : ℕ) : (SI x M j).1 < (SI x M j).2 := by
  by_contra hc
  have := h.mono (not_lt.1 hc); have := SI_med h j; linarith
lemma sp_bd (h : Prof M x) (j : ℕ) : (SI x M j).1 < sp x M j ∧ sp x M j ≤ (SI x M j).2 := by
  have := SI_lt h j; unfold sp; omega
lemma SI_size (h : Prof M x) {D : ℕ} (hM : M ≤ 2^D) (j : ℕ) (hj : j ≤ D) : (SI x M j).2 ≤ (SI x M j).1 + 2^(D-j) := by
  induction j with
  | zero => simpa [SI] using hM
  | succ j ih =>
    have ih := ih (by omega)
    have e : 2^(D-j) = 2 * 2^(D-(j+1)) := by rw [← pow_succ']; congr 1; omega
    rw [SI_succ]; split_ifs with h1
    · simp only; unfold sp; omega
    · simp only; unfold sp; omega
lemma tt_succ (h : Prof M x) (j : ℕ) : tt x M j ≤ tt x M (j+1) := by
  have h2 := sp_bd h j
  unfold tt; rw [SI_succ]; split_ifs with h1
  · exact max_le_max le_rfl (by have := h.mono h2.2; simp only; linarith)
  · exact max_le_max (h.mono h2.1.le) le_rfl
lemma tt_mono (h : Prof M x) : Monotone (tt x M) := monotone_nat_of_le_succ (tt_succ h)
/-- two searches that differ have both discarded almost half -/
lemma diverge (hx : Prof M x) (hy : Prof M y) {ε : ℝ} (hε : ∀ j, |x j - y j| ≤ ε) (j : ℕ) (h : SI x M j ≠ SI y M j) : 1/2 - ε ≤ tt x M j ∧ 1/2 - ε ≤ tt y M j := by
  induction j with
  | zero => exact absurd rfl h
  | succ j ih =>
    by_cases h1 : SI x M j = SI y M j
    · have e : sp x M j = sp y M j := by unfold sp; rw [h1]
      have h3 := abs_le.1 (hε (sp y M j))
      by_cases a : 1/2 ≤ x (sp y M j) <;> by_cases b : 1/2 ≤ y (sp y M j)
      · exact absurd (by rw [SI_succ, SI_succ, e, h1, if_pos a, if_pos b]) h
      · unfold tt; rw [SI_succ, SI_succ, e, if_pos a, if_neg b]
        exact ⟨le_max_of_le_right (by simp only; linarith), le_max_of_le_left (by simp only; linarith)⟩
      · unfold tt; rw [SI_succ, SI_succ, e, if_neg a, if_pos b]
        exact ⟨le_max_of_le_left (by simp only; linarith), le_max_of_le_right (by simp only; linarith)⟩
      · exact absurd (by rw [SI_succ, SI_succ, e, h1, if_neg a, if_neg b]) h
    · have := ih h1
      exact ⟨this.1.trans (tt_succ hx j), this.2.trans (tt_succ hy j)⟩
/-- the profile of depths -/
noncomputable def zz (a : ℝ) (D M : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ := if D ≤ j then 1 else min 1 (max 0 ((tt x M j - a) / (1/2 - 2*a)))
lemma zz_prof {a : ℝ} (ha : 0 < a) (ha2 : a < 1/4) {D : ℕ} (hD : 0 < D) (h : Prof M x) : Prof D (zz a D M x) where
  mono := by
    intro i j hij
    unfold zz
    by_cases h1 : D ≤ i
    · rw [if_pos h1, if_pos (h1.trans hij)]
    · rw [if_neg h1]; split_ifs
      · exact min_le_left _ _
      · exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (by have := tt_mono h hij; linarith) (by linarith)))
  zero := by
    unfold zz; rw [if_neg (by omega)]
    have : tt x M 0 = 0 := by unfold tt SI; simp only; rw [h.zero, h.one]; norm_num
    rw [this, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]; norm_num
  one := by unfold zz; rw [if_pos le_rfl]
lemma zz_close {a : ℝ} (ha : 0 < a) (ha2 : a < 1/4) {D : ℕ} (hx : Prof M x) (hy : Prof M y) {ε : ℝ} (hε : ∀ j, |x j - y j| ≤ ε) (j : ℕ) :
    |zz a D M x j - zz a D M y j| ≤ ε / (1/2 - 2*a) := by
  have hq : 0 < 1/2 - 2*a := by linarith
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have h1 : 0 ≤ ε / (1/2 - 2*a) := div_nonneg h0 hq.le
  unfold zz
  split_ifs with h
  · simpa using h1
  by_cases hs : SI x M j = SI y M j
  · have ht : |tt x M j - tt y M j| ≤ ε := by
      unfold tt; rw [hs]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hε _) ?_)
      rw [show 1 - x (SI y M j).2 - (1 - y (SI y M j).2) = -(x (SI y M j).2 - y (SI y M j).2) by ring, abs_neg]; exact hε _
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using h1) ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using h1) ?_)))
    rw [← sub_div, abs_div, abs_of_pos hq, show tt x M j - a - (tt y M j - a) = tt x M j - tt y M j by ring]
    exact div_le_div_of_nonneg_right ht hq.le
  · obtain ⟨g1, g2⟩ := diverge hx hy hε j hs
    have low : ∀ t, 1/2 - ε ≤ t → 1 - ε / (1/2 - 2*a) ≤ min 1 (max 0 ((t - a) / (1/2 - 2*a))) ∧ min 1 (max 0 ((t - a) / (1/2 - 2*a))) ≤ 1 := by
      intro t ht
      refine ⟨le_min (by linarith) (le_max_of_le_right ?_), min_le_left _ _⟩
      rw [show (1:ℝ) - ε / (1/2 - 2*a) = ((1/2 - 2*a) - ε) / (1/2 - 2*a) by rw [sub_div (1/2 - 2*a), div_self hq.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hq.le
    have l1 := low _ g1; have l2 := low _ g2
    rw [abs_le]; constructor <;> linarith [l1.1, l1.2, l2.1, l2.2]
/-- a label is allowed if the profile is positive there and not yet one before -/
def Ok (x : ℕ → ℝ) (r : ℕ) : Prop := 0 < x r ∧ x (r-1) < 1
/-- the label returned for depth `j` with thresholds `θ` and `U` -/
noncomputable def ret (D M : ℕ) (θ U : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℕ :=
  if j = D then (if U ≤ x (sp x M (j-1)) then sp x M (j-1) else (SI x M (j-1)).2)
  else if θ ≤ x (SI x M (j-1)).1 then (SI x M (j-1)).1 + 1 else if θ ≤ 1 - x (SI x M (j-1)).2 then (SI x M (j-1)).2 else sp x M (j-1)
lemma ok_depth {a : ℝ} (ha : 0 < a) (ha2 : a < 1/4) {D : ℕ} (hD : 0 < D) (hx : Prof M x) {j : ℕ} (hj : Ok (zz a D M x) j) :
    1 ≤ j ∧ j ≤ D ∧ tt x M (j-1) < 1/2 - a ∧ (j ≠ D → a < tt x M j) := by
  have hq : 0 < 1/2 - 2*a := by linarith
  have Z := zz_prof ha ha2 hD hx
  have h1 : 1 ≤ j := by
    by_contra h; have : j = 0 := by omega
    have := hj.1; rw [‹j = 0›, Z.zero] at this; exact lt_irrefl _ this
  have h2 : j ≤ D := by
    by_contra h; have := hj.2; unfold zz at this; rw [if_pos (by omega)] at this; exact lt_irrefl _ this
  refine ⟨h1, h2, ?_, fun h => ?_⟩
  · have := hj.2; unfold zz at this; rw [if_neg (by omega)] at this
    rcases min_lt_iff.1 this with h | h
    · exact absurd h (lt_irrefl _)
    · have := (max_lt_iff.1 h).2
      rw [div_lt_one hq] at this; linarith
  · have := hj.1; unfold zz at this; rw [if_neg (by omega)] at this
    have := (lt_min_iff.1 this).2
    rcases lt_max_iff.1 this with h | h
    · exact absurd h (lt_irrefl _)
    · have := (div_pos_iff_of_pos_right hq).1 h; linarith
lemma ret_ok {a θ U : ℝ} (ha : 0 < a) (ha2 : a < 1/4) (h1 : 0 < θ) (h2 : θ < a) (h3 : 0 < U) (h4 : U < 1) {D : ℕ} (hD : 0 < D) (hM : M ≤ 2^D) (hx : Prof M x) {j : ℕ}
    (hj : Ok (zz a D M x) j) : Ok x (ret D M θ U x j) := by
  obtain ⟨j1, j2, j3, j4⟩ := ok_depth ha ha2 hD hx hj
  obtain ⟨m1, m2⟩ := SI_med hx (j-1)
  obtain ⟨s1, s2⟩ := sp_bd hx (j-1)
  unfold ret
  split_ifs with c1 c2 c3 c4
  · refine ⟨h3.trans_le c2, ?_⟩
    have sz := SI_size hx hM (j-1) (by omega)
    rw [show D-(j-1) = 1 by omega] at sz
    have : sp x M (j-1) - 1 = (SI x M (j-1)).1 := by unfold sp at s1 s2 ⊢; omega
    rw [this]; linarith
  · refine ⟨by linarith, ?_⟩
    have sz := SI_size hx hM (j-1) (by omega)
    rw [show D-(j-1) = 1 by omega] at sz
    have : (SI x M (j-1)).2 - 1 ≤ sp x M (j-1) := by unfold sp at s1 s2 ⊢; omega
    have := hx.mono this; linarith
  · refine ⟨h1.trans_le (c3.trans (hx.mono (Nat.le_succ _))), ?_⟩
    rw [Nat.add_sub_cancel]; linarith
  · exact ⟨by linarith, by have := hx.mono (Nat.sub_le (SI x M (j-1)).2 1); linarith⟩
  · have ht := j4 c1
    have e : tt x M j = tt x M ((j-1)+1) := by rw [Nat.sub_add_cancel j1]
    have low := hx.mono (Nat.sub_le (sp x M (j-1)) 1)
    rw [e] at ht; unfold tt at ht; rw [SI_succ] at ht
    split_ifs at ht with c5
    · refine ⟨by linarith, ?_⟩
      rcases lt_max_iff.1 ht with h | h
      · simp only at h; linarith
      · simp only at h; linarith
    · refine ⟨?_, by linarith⟩
      rcases lt_max_iff.1 ht with h | h
      · simp only at h; linarith
      · simp only at h; linarith
end
end OrderedCuts
