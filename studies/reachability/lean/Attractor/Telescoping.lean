import Mathlib

/-!
# Lemma 4.2 (telescoping), for scales `u = 2^i`

`Z i p` is the potential `z(p, 2^i)`. One period of the telescoping sum is `7`, as `128 = 2^7`.
-/

open Finset

namespace Attractor

variable {P : Type*} [Fintype P]

/-- entropy bound: `∑ μ log(G/μ) ≤ G log |P|` -/
theorem entropy_bound (μ : P → ℝ) (hμ : ∀ p, 0 < μ p) [Nonempty P] :
    ∑ p, μ p * Real.log ((∑ q, μ q) / μ p) ≤ (∑ q, μ q) * Real.log (Fintype.card P) := by
  set G : ℝ := ∑ q, μ q with hG
  have hGpos : 0 < G := Finset.sum_pos (fun p _ => hμ p) univ_nonempty
  have card : (0:ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have h : ∀ p, μ p * Real.log (G / μ p) ≤
      μ p * Real.log (Fintype.card P) + (G / Fintype.card P - μ p) := by
    intro p
    have h0 : 0 < G / μ p / Fintype.card P := div_pos (div_pos hGpos (hμ p)) card
    have h1 := Real.log_le_sub_one_of_pos h0
    rw [Real.log_div (div_pos hGpos (hμ p)).ne' card.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hμ p).le
    have h3 : μ p * (G / μ p / Fintype.card P - 1) = G / Fintype.card P - μ p := by
      have := (hμ p).ne'
      field_simp
    nlinarith
  refine le_trans (sum_le_sum fun p _ => h p) ?_
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← hG]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card P : ℝ) * (G / Fintype.card P) = G := by field_simp
  rw [this]
  linarith

/-- the positive part of the logarithm is at most the logarithm plus the inverse ratio -/
theorem posLog_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    max 0 (Real.log (a / b)) ≤ Real.log (a / b) + b / a := by
  have hpos : 0 < b / a := div_pos hb ha
  refine max_le ?_ (by linarith)
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 : Real.log (b / a) = - Real.log (a / b) := by
    rw [← Real.log_inv, inv_div]
  linarith

theorem telescoping (μ : P → ℝ) (hμ : ∀ p, 0 < μ p) [Nonempty P] (Z : ℕ → P → ℝ)
    (hlow : ∀ i p, μ p ≤ Z i p) (hup : ∀ i p, Z i p ≤ ∑ q, μ q)
    (k : ℕ) (C : ℝ) (hC : ∀ i, ∑ p, μ p * (Z (i + k) p / Z i p) ≤ C * ∑ q, μ q) (N : ℕ) :
    ∑ i ∈ range N, ∑ p, μ p * max 0 (Real.log (Z i p / Z (i + k) p)) ≤
      (∑ q, μ q) * (k * Real.log (Fintype.card P) + C * N) := by
  have hZ : ∀ i p, 0 < Z i p := fun i p => lt_of_lt_of_le (hμ p) (hlow i p)
  -- signed sum for one position
  have tele : ∀ (f : ℕ → ℝ) (N : ℕ), ∑ i ∈ range N, (f i - f (i + k)) =
      ∑ i ∈ range k, (f i - f (i + N)) := by
    intro f N
    have h1 : ∑ i ∈ range (N + k), f i = ∑ i ∈ range N, f i + ∑ i ∈ range k, f (N + i) :=
      sum_range_add f N k
    have h2 : ∑ i ∈ range (k + N), f i = ∑ i ∈ range k, f i + ∑ i ∈ range N, f (k + i) :=
      sum_range_add f k N
    rw [add_comm k N] at h2
    simp only [sum_sub_distrib]
    have h3 : ∑ i ∈ range k, f (N + i) = ∑ i ∈ range k, f (i + N) :=
      sum_congr rfl fun i _ => by rw [add_comm]
    have h4 : ∑ i ∈ range N, f (k + i) = ∑ i ∈ range N, f (i + k) :=
      sum_congr rfl fun i _ => by rw [add_comm]
    linarith
  have signed : ∀ p, ∑ i ∈ range N, Real.log (Z i p / Z (i + k) p) ≤
      k * Real.log ((∑ q, μ q) / μ p) := by
    intro p
    have e : ∀ i, Real.log (Z i p / Z (i + k) p) =
        (fun i => Real.log (Z i p)) i - (fun i => Real.log (Z i p)) (i + k) := fun i =>
      Real.log_div (hZ i p).ne' (hZ (i + k) p).ne'
    rw [sum_congr rfl fun i _ => e i, tele]
    have hG : 0 < ∑ q, μ q := lt_of_lt_of_le (hZ 0 p) (hup 0 p)
    calc ∑ i ∈ range k, (Real.log (Z i p) - Real.log (Z (i + N) p))
        ≤ ∑ _i ∈ range k, Real.log ((∑ q, μ q) / μ p) := by
          refine sum_le_sum fun i _ => ?_
          rw [Real.log_div hG.ne' (hμ p).ne']
          have h1 := Real.log_le_log (hZ i p) (hup i p)
          have h2 := Real.log_le_log (hμ p) (hlow (i + N) p)
          linarith
      _ = k * Real.log ((∑ q, μ q) / μ p) := by simp
  calc ∑ i ∈ range N, ∑ p, μ p * max 0 (Real.log (Z i p / Z (i + k) p))
      ≤ ∑ i ∈ range N, ∑ p, (μ p * Real.log (Z i p / Z (i + k) p) + μ p * (Z (i + k) p / Z i p)) := by
        refine sum_le_sum fun i _ => sum_le_sum fun p _ => ?_
        have := mul_le_mul_of_nonneg_left (posLog_le (hZ i p) (hZ (i + k) p)) (hμ p).le
        linarith
    _ = ∑ p, μ p * ∑ i ∈ range N, Real.log (Z i p / Z (i + k) p) +
          ∑ i ∈ range N, ∑ p, μ p * (Z (i + k) p / Z i p) := by
        simp only [sum_add_distrib]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun p _ => (mul_sum _ _ _).symm
    _ ≤ ∑ p, μ p * (k * Real.log ((∑ q, μ q) / μ p)) + ∑ _i ∈ range N, C * ∑ q, μ q :=
        add_le_add (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (signed p) (hμ p).le)
          (sum_le_sum fun i _ => hC i)
    _ = k * ∑ p, μ p * Real.log ((∑ q, μ q) / μ p) + C * N * ∑ q, μ q := by
        have e1 : ∑ p, μ p * (k * Real.log ((∑ q, μ q) / μ p)) =
            k * ∑ p, μ p * Real.log ((∑ q, μ q) / μ p) := by
          rw [mul_sum]
          exact sum_congr rfl fun p _ => mul_left_comm _ _ _
        have e2 : ∑ _i ∈ range N, C * ∑ q, μ q = C * N * ∑ q, μ q := by
          rw [sum_const, card_range, nsmul_eq_mul]
          ring
        rw [e1, e2]
    _ ≤ k * ((∑ q, μ q) * Real.log (Fintype.card P)) + C * N * ∑ q, μ q := by
        have := mul_le_mul_of_nonneg_left (entropy_bound μ hμ) (Nat.cast_nonneg (α := ℝ) k)
        linarith
    _ = (∑ q, μ q) * (k * Real.log (Fintype.card P) + C * N) := by ring

end Attractor
