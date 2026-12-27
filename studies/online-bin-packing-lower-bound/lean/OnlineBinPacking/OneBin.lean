import OnlineBinPacking.Defs

/-! What fits into one bin within one exit (sections 6 and 7). -/

open Finset
set_option linter.all false
namespace OnlineBinPacking
/-- the small constant `τ` -/
noncomputable def ta : ℝ := 1/10^12

/-- One bin within one exit. `X/12642` is the nominal size of its small items, `a` the number of adaptive items, and the bin gets
`n` items in choice 1, `p, q` in choice 2, `r, s` in choice 3. -/
structure Bin (γ Lt La : ℝ) (X a n p q r s : ℕ) : Prop where
  g0 : 0 < γ
  g1 : γ ≤ ta/5
  lt : (X:ℝ)/12642 - 126420*ta ≤ Lt
  la : (1+ta)/7 * a ≤ La
  c1 : Lt + La + (1+2*ta)/2 * n ≤ 1
  c2 : Lt + La + (1+ta)/3 * p + (1+ta)/2 * q ≤ 1
  c3 : Lt + La + (5-2*ta-3*γ)/14 * r + (7+γ)/14 * s ≤ 1

variable {γ Lt La : ℝ} {X a n p q r s : ℕ}

lemma Bin.r_le (h : Bin γ Lt La X a n p q r s) : r ≤ 2 := by
  by_contra hr
  have h3 : (3:ℝ) ≤ r := by exact_mod_cast (by omega : 3 ≤ r)
  have := h.c3; have := h.la; have := h.lt; have := h.g0; have := h.g1
  have hX : (0:ℝ) ≤ X := Nat.cast_nonneg _
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have e1 : (0:ℝ) ≤ (1+ta)/7*a := by unfold ta; positivity
  have e2 : (0:ℝ) ≤ (7+γ)/14*s := by positivity
  have e3 : (0.35:ℝ) ≤ (5-2*ta-3*γ)/14 := by unfold ta at *; linarith
  have e4 : (0.35:ℝ)*3 ≤ (5-2*ta-3*γ)/14*r := mul_le_mul e3 h3 (by norm_num) (by linarith)
  unfold ta at *; linarith

/-- the nominal loads are at most one -/
lemma Bin.nominal (h : Bin γ Lt La X a n p q r s) :
    X + 1806*a + 6321*n ≤ 12642 ∧ X + 1806*a + 4214*p + 6321*q ≤ 12642 ∧ X + 1806*a + 4515*r + 6321*s ≤ 12642 := by
  have hr := h.r_le
  have c1 := h.c1; have c2 := h.c2; have c3 := h.c3; have la := h.la; have lt := h.lt; have g0 := h.g0; have g1 := h.g1
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hp : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hgs : 0 ≤ γ*s := by positivity
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    have : (12643:ℝ) ≤ X + 1806*a + 6321*n := by exact_mod_cast (by omega : 12643 ≤ X + 1806*a + 6321*n)
    unfold ta at *; linarith
  · by_contra hc
    have : (12643:ℝ) ≤ X + 1806*a + 4214*p + 6321*q := by exact_mod_cast (by omega : 12643 ≤ X + 1806*a + 4214*p + 6321*q)
    unfold ta at *; linarith
  · by_contra hc
    have : (12643:ℝ) ≤ X + 1806*a + 4515*r + 6321*s := by exact_mod_cast (by omega : 12643 ≤ X + 1806*a + 4515*r + 6321*s)
    interval_cases r <;> push_cast at * <;> unfold ta at * <;> linarith

/-- weight at most seven -/
lemma Bin.seven (h : Bin γ Lt La X a n p q r s) : X + 1806*(a+n+p+q+r+s) ≤ 12642 := by
  obtain ⟨h1, h2, h3⟩ := h.nominal
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X + 1806*a := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = p + q := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = r + s := ⟨_, rfl⟩
  have b1 : n ≤ 2 := by omega
  have b2 : u ≤ 3 := by omega
  have b3 : v ≤ 2 := by omega
  interval_cases n <;> interval_cases u <;> interval_cases v <;> omega

/-- strictly less than seven if every small item is larger than nominal -/
lemma Bin.strict (h : Bin γ Lt La X a n p q r s) (hX : 0 < X) (hL : (X:ℝ)*(1+28*ta)/12642 ≤ Lt) : X + 1806*(a+n+p+q+r+s) < 12642 := by
  obtain ⟨h1, h2, h3⟩ := h.nominal
  have hr := h.r_le
  have c1 := h.c1; have c3 := h.c3; have la := h.la; have g0 := h.g0; have g1 := h.g1
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hgs : 0 ≤ γ*s := by positivity
  -- nothing after the adaptive stage: the load is not nominally full
  have k0 : X + 1806*a ≠ 12642 := by
    intro e
    have e' : (X:ℝ) + 1806*a = 12642 := by exact_mod_cast e
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    unfold ta at *; linarith
  have k5 : ¬ (r = 2 ∧ X + 1806*a = 3612) := by
    rintro ⟨e1, e2⟩
    have ha1 : a ≤ 1 := by omega
    have e' : (X:ℝ) + 1806*a = 3612 := by exact_mod_cast e2
    have hXb : (1806:ℝ) ≤ X := by exact_mod_cast (by omega : 1806 ≤ X)
    rw [e1] at c3; push_cast at c3
    unfold ta at *; linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X + 1806*a := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = p + q := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = r + s := ⟨_, rfl⟩
  have b1 : n ≤ 2 := by omega
  have b2 : u ≤ 3 := by omega
  have b3 : v ≤ 2 := by omega
  interval_cases n <;> interval_cases u <;> interval_cases v <;> omega

/-- a bin opened by an adaptive item: at most five further items -/
lemma Bin.five (h : Bin γ Lt La X a n p q r s) (ha : 0 < a) (hL0 : 0 ≤ Lt) (hL : ((1+ta)*a + 5*γ)/7 ≤ La) : a+n+p+q+r+s ≤ 6 := by
  obtain ⟨h1, h2, h3⟩ := h.nominal
  have c3 := h.c3; have g0 := h.g0; have g1 := h.g1; have lt := h.lt
  by_cases h2' : a = 2 ∧ 2 ≤ r + s
  · exfalso
    obtain ⟨e, e2⟩ := h2'
    -- two adaptive items and two more items in choice 3 do not fit
    have hX0 : X = 0 := by omega
    have hr2 : r = 2 := by omega
    have hs0 : s = 0 := by omega
    rw [e] at hL; rw [hr2, hs0] at c3
    push_cast at hL c3
    linarith
  · have b0 : a ≤ 7 := by omega
    have b1 : n ≤ 2 := by omega
    obtain ⟨u, hu⟩ : ∃ u, u = p + q := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = r + s := ⟨_, rfl⟩
    have b2 : u ≤ 3 := by omega
    have b3 : v ≤ 2 := by omega
    have b7 : a ≠ 7 := by
      rintro rfl
      have la := h.la; have c1 := h.c1
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
      push_cast at la
      unfold ta at *; linarith
    interval_cases a <;> interval_cases u <;> interval_cases v <;> omega
/-- a bin with nothing before the last stages -/
lemma Bin.later (h : Bin γ Lt La 0 0 n p q r s) (hL0 : 0 ≤ Lt) (hLa : 0 ≤ La) : n ≤ 1 ∧ p + q ≤ 2 ∧ q ≤ 1 ∧ r + s ≤ 2 ∧ s ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := h.nominal
  have c1 := h.c1; have c2 := h.c2; have c3 := h.c3; have g0 := h.g0
  have hr := h.r_le
  have b1 : n ≠ 2 := by
    rintro rfl; push_cast at c1; unfold ta at *; linarith
  have b2 : ¬ (p = 3 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩; push_cast at c2; unfold ta at *; linarith
  have b3 : ¬ (p = 0 ∧ q = 2) := by
    rintro ⟨rfl, rfl⟩; push_cast at c2; unfold ta at *; linarith
  have b4 : ¬ (r = 0 ∧ s = 2) := by
    rintro ⟨rfl, rfl⟩; push_cast at c3; unfold ta at *; linarith
  omega
end OnlineBinPacking
