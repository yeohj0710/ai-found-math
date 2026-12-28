import RePairBound.Small.Rounds

/-! The best power in closed form. -/

open Finset
set_option linter.all false
namespace RP.Ex
/-- the best power in closed form -/
theorem optimal {S n g Λ H : ℝ} (S0 : 0 < S) (n1 : 1 ≤ n) (g1 : 1 ≤ g) (H1 : 0 < H) (L6 : 6 ≤ Λ) (hn : Real.log (6*n) ≤ Λ)
    (F : ∀ k : ℕ, S^(k+1) ≤ 6 * n * (599040 * k * (g * Λ))^(k*(k+1)/2) * H^k) :
    S ≤ max 1 H * Real.exp (√(2 * Real.log (6*n) * Real.log (599040 * g * Λ^2))) := by
  obtain ⟨N, hN⟩ : ∃ N, N = Real.log (6*n) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Real.log (599040 * g * Λ^2) := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; exact Real.log_pos (by linarith)
  have A1 : (599040:ℝ) ≤ 599040 * g * Λ^2 := by
    have : (1:ℝ) ≤ g * Λ^2 := one_le_mul_of_one_le_of_one_le g1 (one_le_pow₀ (by linarith))
    calc (599040:ℝ) = 599040 * 1 := by ring
      _ ≤ 599040 * (g * Λ^2) := by linarith
      _ = _ := by ring
  have A0 : 0 < 599040 * g * Λ^2 := by linarith
  have D2 : 2 ≤ D := by
    rw [hD, Real.le_log_iff_exp_le A0]
    refine le_trans ?_ A1
    have e := Real.exp_one_lt_d9
    have p := Real.exp_pos 1
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = √(2 * N / D) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have xx : x * x = 2 * N / D := by rw [hx]; exact Real.mul_self_sqrt (by positivity)
  have xD : x * x * D = 2 * N := by rw [xx]; field_simp
  have xL : x ≤ Λ := by
    have : x * x ≤ Λ * Λ := by
      rw [← hN] at hn
      nlinarith [mul_self_nonneg x]
    exact abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
  -- the power
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈x⌉₊ - 1 := ⟨_, rfl⟩
  have c1 : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 x0
  have k1 : x ≤ (k:ℝ) + 1 := by
    have : k + 1 = ⌈x⌉₊ := by omega
    have e : ((k + 1 : ℕ):ℝ) = ⌈x⌉₊ := by rw [this]
    push_cast at e; rw [e]; exact Nat.le_ceil x
  have k2 : (k:ℝ) ≤ x := by
    have := Nat.ceil_lt_add_one x0.le
    have e : ((k + 1 : ℕ):ℝ) = ⌈x⌉₊ := by rw [show k + 1 = ⌈x⌉₊ by omega]
    push_cast at e; linarith
  have k0 : (0:ℝ) ≤ k := by positivity
  have F' : S^(k+1) ≤ 6 * n * (599040 * g * Λ^2)^(k*(k+1)/2) * (max 1 H)^k := by
    refine (F k).trans ?_
    have q : 599040 * k * (g * Λ) ≤ 599040 * g * Λ^2 := by
      have : (k:ℝ) * Λ ≤ Λ * Λ := mul_le_mul_of_nonneg_right (k2.trans xL) (by linarith)
      calc _ = 599040 * g * (k * Λ) := by ring
        _ ≤ 599040 * g * (Λ * Λ) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have p : 0 ≤ 599040 * k * (g * Λ) := by positivity
    gcongr
    exact le_max_right _ _
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 H := ⟨_, rfl⟩
  rw [← hM] at F' ⊢
  have M1 : 1 ≤ M := by rw [hM]; exact le_max_left _ _
  have M0 : 0 < M := by linarith
  have G := Real.log_le_log (by positivity) F'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, ← hN, ← hD] at G
  have tri : ((k*(k+1)/2 : ℕ):ℝ) = k * (k+1) / 2 := by
    have : 2 * (k*(k+1)/2) = k*(k+1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have : (2:ℝ) * ((k*(k+1)/2 : ℕ):ℝ) = k*(k+1) := by exact_mod_cast this
    linarith
  rw [tri] at G; push_cast at G
  have LM : 0 ≤ Real.log M := Real.log_nonneg M1
  have key : Real.log S ≤ Real.log M + x * D := by
    refine le_of_mul_le_mul_left (a := (k:ℝ)+1) ?_ (by positivity)
    have a : N ≤ ((k:ℝ)+1) * (x * D / 2) := by
      have : x * (x * D / 2) ≤ ((k:ℝ)+1) * (x * D / 2) := mul_le_mul_of_nonneg_right k1 (by positivity)
      nlinarith
    have b : (k:ℝ) * (k+1) / 2 * D ≤ ((k:ℝ)+1) * (x * D / 2) := by
      have : (k:ℝ) * ((k+1) * D / 2) ≤ x * ((k+1) * D / 2) := mul_le_mul_of_nonneg_right k2 (by positivity)
      nlinarith
    nlinarith
  have e : x * D = √(2 * N * D) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    calc 2 * N * D = x * x * D * D := by rw [xD]
      _ = _ := by ring
  rw [← hN, ← hD, ← e]
  calc S = Real.exp (Real.log S) := (Real.exp_log S0).symm
    _ ≤ Real.exp (Real.log M + x * D) := Real.exp_le_exp.2 key
    _ = _ := by rw [Real.exp_add, Real.exp_log M0]
end RP.Ex
namespace RP
/-- **Re-Pair and small grammars.** `S ≤ 9 L² h · exp √(2 ln(6n) ln(599040 g L²))` with `L = 6 + ⌊log₂ n⌋`. -/
theorem re_pair_exp {α : Type*} [DecidableEq α] {s : List α} (s0 : s ≠ []) (g : Grammar α) (hg : g.exp g.start = s) {t : ℕ} {T : List (α ⊕ ℕ)} (hr : RePair s t T) (stop : ∀ u v, cnt u v T ≤ 1)
    {h : ℕ} (hh : ∀ v, g.rk v < h) :
    ((2 * t + T.length : ℕ) : ℝ) ≤ 9 * (Nat.log 2 s.length + 6 : ℝ)^2 * h * Real.exp (√(2 * Real.log (6 * s.length) * Real.log (599040 * g.size * (Nat.log 2 s.length + 6 : ℝ)^2))) := by
  have hp : (1:ℝ) ≤ h := by exact_mod_cast (by have := hh g.start; omega : 1 ≤ h)
  have n0 := List.length_pos_iff.2 s0
  have n1 : (1:ℝ) ≤ s.length := by exact_mod_cast n0
  have l0 : (0:ℝ) ≤ Nat.log 2 s.length := by positivity
  have L36 : (36:ℝ) ≤ (Nat.log 2 s.length + 6 : ℝ)^2 := by nlinarith
  have H1 : (1:ℝ) ≤ 9 * (Nat.log 2 s.length + 6 : ℝ)^2 * h := by nlinarith
  have hn : Real.log (6 * s.length) ≤ Nat.log 2 s.length + 6 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have a : s.length < 2^(Nat.log 2 s.length + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have a' : (s.length:ℝ) ≤ 2^(Nat.log 2 s.length + 1) := by exact_mod_cast a.le
    have e2 : (2:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    calc (6:ℝ) * s.length ≤ 2^5 * 2^(Nat.log 2 s.length + 1) := mul_le_mul (by norm_num) a' (by positivity) (by positivity)
      _ = 2^(Nat.log 2 s.length + 6) := by rw [← pow_add]; congr 1; omega
      _ ≤ (Real.exp 1)^(Nat.log 2 s.length + 6) := pow_le_pow_left₀ (by norm_num) e2 _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have g1 : (1:ℝ) ≤ g.size := by
    obtain ⟨B, _⟩ := g.hier3 hg s0 hh
    exact_mod_cast B.G1
  rcases Nat.eq_zero_or_pos (2 * t + T.length) with z | z
  · rw [z]; push_cast; positivity
  have F := Ex.optimal (S := ((2 * t + T.length : ℕ) : ℝ)) (by exact_mod_cast z) n1 g1 (by linarith) (by linarith) hn (fun k => re_pair_uniform s0 g hg hr stop hh k)
  rwa [max_eq_right H1] at F
end RP
