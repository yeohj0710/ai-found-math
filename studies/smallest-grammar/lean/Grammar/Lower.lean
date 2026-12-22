import Grammar.LowGamma
import Grammar.Joint

/-! # Theorem 1.2, tightness -/

namespace Grammar

open Low

/-- if `r / ln (2+r) ≤ K y / ln (2+y)`, then the two logarithms are comparable -/
theorem logs_close {r y K : ℝ} (hr : 1 ≤ r) (hy : 1 ≤ y) (hK : 1 ≤ K)
    (h : r / Real.log (2 + r) ≤ K * (y / Real.log (2 + y))) :
    Real.log (2 + r) ≤ (2 + 2 * Real.log (6 * K)) * Real.log (2 + y) := by
  have e1 : ∀ x : ℝ, 1 ≤ x → 1 ≤ Real.log (2 + x) := fun x hx => by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have h1 := e1 r hr
  have h2 := e1 y hy
  set w := Real.sqrt (2 + r) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hw2 : w ^ 2 = 2 + r := Real.sq_sqrt (by linarith)
  have h3 : Real.log (2 + r) = 2 * Real.log w := by rw [← hw2, Real.log_pow]; norm_num
  have h4 := Real.log_le_sub_one_of_pos hw0
  have h5 : w / 6 ≤ r / Real.log (2 + r) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith), h3]
    nlinarith
  have h6 : y / Real.log (2 + y) ≤ y := div_le_self (by linarith) h2
  have h7 : w ≤ 6 * K * (2 + y) := by
    have : K * (y / Real.log (2 + y)) ≤ K * y := mul_le_mul_of_nonneg_left h6 (by linarith)
    nlinarith
  have h8 := Real.log_le_log hw0 h7
  rw [Real.log_mul (by positivity) (by positivity)] at h8
  have h9 : 0 ≤ Real.log (6 * K) := Real.log_nonneg (by linarith)
  rw [h3]; nlinarith

theorem arith {d r H L K : ℝ} (hL : L ≠ 0) (hK : K ≠ 0) :
    435 * (d * r) * (10 * (H * r)) / (L / K) = 1113600 * K * (d * H * r ^ 2 / (256 * L)) := by
  field_simp; ring

set_option maxHeartbeats 1000000 in
/-- Theorem 1.2, tightness -/
theorem tight : Tight := by
  obtain ⟨C₀, hC₀⟩ := joint_upper
  set K : ℝ := 97280 * max C₀ 1 with hK
  have hC1 : 1 ≤ max C₀ 1 := le_max_right _ _
  have hK1 : 1 ≤ K := by linarith
  set K₂ : ℝ := 2 + 2 * Real.log (6 * K) with hK₂
  have hK₂1 : 1 ≤ K₂ := by have := Real.log_nonneg (show 1 ≤ 6 * K by linarith); linarith
  have hKK : 1 ≤ K * K₂ := by nlinarith
  refine ⟨1 / (K * K₂ * 1113600), 435, by positivity, fun r d n hr hd hn => ?_⟩
  obtain ⟨D, hD⟩ := hard hr
  have hMe : Mm r = 4 ^ (r + 2) := rfl
  have hM := Mm_big D
  have hd0 : 0 < d := hd
  have hnd : Mm r ≤ n / d := by rw [Nat.le_div_iff_mul_le hd0, mul_comm]; exact hn
  set H := Nat.log (Mm r) (n / d) with hHd
  have hH : 1 ≤ H := Nat.le_log_of_pow_le (by omega) (by rwa [pow_one])
  have hN1 : d * Mm r ^ H ≤ n := by
    have := Nat.pow_log_le_self (Mm r) (show n / d ≠ 0 by omega)
    rw [Nat.le_div_iff_mul_le hd0] at this
    rw [mul_comm]; exact this
  have hN2 : n < Mm r ^ (H + 1) * d := by
    rw [← Nat.div_lt_iff_lt_mul hd0]; exact Nat.lt_pow_succ_log_self (by omega) _
  have hlen : (Zs D H d n).length = n := by simp [Zs]
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.mul_pos hd0 (pow_pos Mm_pos _)) hN1
  have hne : Zs D H d n ≠ [] := List.ne_nil_of_length_pos (by omega)
  have g1 := low_size (D := D) hN1 hne
  have d1 := delta_low (D := D) (H := H) (n := n) hd
  have d2 := delta_ge (D := D) hN1
  have c1 : (gamma (Zs D H d n) : ℝ) ≤ 435 * (d * r) := by
    exact_mod_cast gamma_low (D := D) hH hd hN1
  have c2 := delta_le_gamma (Zs D H d n)
  have u1 := (hC₀ ℕ (Zs D H d n) hne).1
  refine ⟨Zs D H d n, hlen, ?_⟩
  rw [hlen] at u1
  set γ : ℝ := (gamma (Zs D H d n) : ℝ)
  set δ : ℝ := delta (Zs D H d n)
  set g : ℝ := (smallest (Zs D H d n) : ℝ)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hδ : 0 < δ := by linarith
  have hγ : 0 < γ := by linarith
  set y := γ / δ with hy
  have hy1 : 1 ≤ y := (one_le_div hδ).2 c2
  have hγy : γ = δ * y := by rw [hy]; field_simp
  have e1 : ∀ x : ℝ, 1 ≤ x → 1 ≤ Real.log (2 + x) := fun x hx => by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have L1 := e1 r hr'
  have L2 := e1 y hy1
  -- `ℓ(γ) = O(H r)`
  have hell : ell n γ ≤ 10 * (H * r) := by
    unfold ell
    have h1 : (n:ℝ) / γ ≤ (Mm r : ℝ) ^ (H + 1) := by
      rw [div_le_iff₀ hγ]
      have h2 : (n:ℝ) ≤ (Mm r : ℝ) ^ (H + 1) * d := by exact_mod_cast hN2.le
      exact h2.trans (mul_le_mul_of_nonneg_left (d2.trans c2) (by positivity))
    have h2 := Real.log_le_log (by positivity) h1
    have h3 : Real.log ((Mm r : ℝ) ^ (H + 1)) = (H + 1) * ((r + 2) * (2 * Real.log 2)) := by
      rw [Real.log_pow, hMe]
      push_cast
      rw [Real.log_pow, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have h4 := Real.log_two_lt_d9
    have h5 : ((H:ℝ) + 1) * ((r + 2) * (2 * Real.log 2)) ≤ (2 * H) * ((3 * r) * (2 * 0.7)) := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      gcongr <;> linarith
    have h6 : 1 ≤ (H:ℝ) * r := by nlinarith
    rw [h3] at h2
    nlinarith
  have hell0 : 0 ≤ ell n γ := by
    unfold ell
    have : γ ≤ n := by have := gamma_length (Zs D H d n); rw [hlen] at this; exact Nat.cast_le.2 this
    have := Real.log_nonneg ((one_le_div hγ).2 this); linarith
  -- the grammar is large
  have hg : d * H * r ^ 2 / (256 * Real.log (2 + r)) ≤ g := by
    have h1 : (d * H : ℝ) * (r ^ 2 / (8 * Real.log (2 + r))) ≤ 32 * g :=
      (mul_le_mul_of_nonneg_left hD (by positivity)).trans g1
    have h2 : d * H * (r:ℝ) ^ 2 / (256 * Real.log (2 + r)) =
        (d * H : ℝ) * (r ^ 2 / (8 * Real.log (2 + r))) / 32 := by field_simp; ring
    rw [h2]; linarith
  -- comparison of the logarithms
  have hX : 0 ≤ γ * ell n γ / Real.log (2 + y) := by positivity
  have hup : g ≤ max C₀ 1 * (γ * (10 * (H * r)) / Real.log (2 + y)) := by
    refine u1.trans ((mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hX).trans ?_)
    gcongr
  have hcmp : (r:ℝ) / Real.log (2 + r) ≤ K * (y / Real.log (2 + y)) := by
    have h1 := hg.trans hup
    have h2 : max C₀ 1 * (γ * (10 * (H * r)) / Real.log (2 + y)) ≤
        max C₀ 1 * ((38 * d * y) * (10 * (H * r)) / Real.log (2 + y)) := by
      rw [hγy]; gcongr
    have h3 : (d * H * r : ℝ) / 256 * (r / Real.log (2 + r)) ≤
        (d * H * r : ℝ) / 256 * (K * (y / Real.log (2 + y))) := by
      calc _ = d * H * (r:ℝ) ^ 2 / (256 * Real.log (2 + r)) := by field_simp
        _ ≤ _ := h1.trans h2
        _ = _ := by rw [hK]; field_simp; ring
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hlog := logs_close hr' hy1 hK1 hcmp
  rw [← hK₂] at hlog
  have hyr : r ≤ K * K₂ * y := by
    rw [div_le_iff₀ (by linarith), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hcmp
    have h1 : (r:ℝ) * Real.log (2 + y) ≤ (K * K₂ * y) * Real.log (2 + y) := by
      calc _ ≤ K * y * Real.log (2 + r) := hcmp
        _ ≤ K * y * (K₂ * Real.log (2 + y)) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hc0 : 0 < K * K₂ * 1113600 := by positivity
  refine ⟨?_, by linarith, ?_, c1, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc0]
    nlinarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc0]
    have h1 : (d * r : ℝ) ≤ δ * (K * K₂ * y) := mul_le_mul d2 hyr (by positivity) (by positivity)
    have h2 : δ * (K * K₂ * y) = K * K₂ * γ := by rw [hγy]; ring
    have h3 : 0 ≤ K * K₂ * γ := by positivity
    nlinarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc0]
    have h1 : γ * ell n γ / Real.log (2 + y) ≤ 435 * (d * r) * (10 * (H * r)) / (Real.log (2 + r) / K₂) := by
      apply div_le_div₀ (by positivity) (mul_le_mul c1 hell hell0 (by positivity)) (by positivity)
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : 435 * (d * r : ℝ) * (10 * (H * r)) / (Real.log (2 + r) / K₂) =
        1113600 * K₂ * (d * H * r ^ 2 / (256 * Real.log (2 + r))) :=
      arith (by positivity) (by positivity)
    have hg0 : 0 ≤ g := by positivity
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 1113600 * K₂ * g := mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ K₂) hg0]

end Grammar
