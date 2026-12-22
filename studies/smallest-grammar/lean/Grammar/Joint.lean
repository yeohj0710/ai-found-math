import Grammar.Master

/-! # Theorem 1.2, upper bounds -/

namespace Grammar

/-- the choice of `b` -/
theorem choose_b {y : ℝ} (hy : 1 ≤ y) : ∃ b : ℕ, 2 ≤ b ∧ Real.log (2 + y) ≤ 13 * b ∧
    (((3:ℝ) / 2) ^ b) ^ 8 * ((1 + Real.log y) * Real.log (2 + y)) ≤ 657 * 16 * y := by
  have h0 : 0 < y := by linarith
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hl3 : Real.log (2 + y) ≤ 2 + Real.log y := by
    have h1 : Real.log (2 + y) ≤ Real.log (3 * y) := Real.log_le_log (by linarith) (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
    rw [Real.log_mul (by norm_num) h0.ne'] at h1
    linarith
  have hl32 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have hl32' : Real.log (3/2) ≤ 1/2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num); linarith
  set c := 16 * Real.log (3/2) with hc
  have hc0 : 0 < c := by positivity
  set w := y ^ ((1:ℝ)/4) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hy (by norm_num)
  have hw4 : w ^ 4 = y := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have hlw : Real.log y = 4 * Real.log w := by rw [← hw4, Real.log_pow]; norm_num
  have hlw' := Real.log_le_sub_one_of_pos (show 0 < w by linarith)
  have hlogw : 0 ≤ Real.log w := Real.log_nonneg hw1
  have hprod : (1 + Real.log y) * Real.log (2 + y) ≤ 16 * w ^ 2 := by
    calc (1 + Real.log y) * Real.log (2 + y) ≤ (4 * w) * (4 * w) :=
          mul_le_mul (by linarith) (by linarith) (Real.log_nonneg (by linarith)) (by linarith)
      _ = _ := by ring
  have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw1
  refine ⟨max 2 ⌊Real.log y / c⌋₊, le_max_left _ _, ?_, ?_⟩
  · have h1 := Nat.lt_floor_add_one (Real.log y / c)
    have h2 : ((⌊Real.log y / c⌋₊ : ℕ) : ℝ) ≤ ((max 2 ⌊Real.log y / c⌋₊ : ℕ) : ℝ) :=
      Nat.cast_le.2 (le_max_right _ _)
    have h3 : (2:ℝ) ≤ ((max 2 ⌊Real.log y / c⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 _
    rw [div_lt_iff₀ hc0] at h1
    have h4 : c ≤ 8 := by linarith
    have h5 : Real.log y ≤ (((max 2 ⌊Real.log y / c⌋₊ : ℕ) : ℝ) + 1) * 8 := by
      refine h1.le.trans (mul_le_mul (by linarith) h4 hc0.le (by linarith))
    linarith
  · have hB : (((3:ℝ) / 2) ^ (max 2 ⌊Real.log y / c⌋₊)) ^ 8 ≤ 657 * w ^ 2 := by
      rcases max_choice 2 ⌊Real.log y / c⌋₊ with h | h <;> rw [h]
      · have : (((3:ℝ) / 2) ^ 2) ^ 8 ≤ 657 := by norm_num
        linarith
      · have h1 : ((⌊Real.log y / c⌋₊ : ℕ) : ℝ) ≤ Real.log y / c := Nat.floor_le (by positivity)
        rw [le_div_iff₀ hc0] at h1
        have h2 : (((3:ℝ) / 2) ^ ⌊Real.log y / c⌋₊) ^ 8 ≤ w ^ 2 := by
          rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Real.log_pow]
          push_cast
          linarith
        linarith
    calc _ ≤ 657 * w ^ 2 * (16 * w ^ 2) := by
          refine mul_le_mul hB hprod ?_ (by positivity)
          exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
      _ = _ := by rw [← hw4]; ring

/-- Theorem 1.2, upper bounds -/
theorem joint_upper : JointUpper := by
  obtain ⟨C, hC, h⟩ := Parts.master
  have first : ∀ (α : Type) (T : List α), T ≠ [] → (smallest T : ℝ) ≤
      C * 11000 * (gamma T * ell T.length (gamma T) / Real.log (2 + gamma T / delta T)) := by
    intro α T h0
    have hδ := one_delta h0
    have hδγ := delta_le_gamma T
    have hγn : (gamma T : ℝ) ≤ T.length := Nat.cast_le.2 (gamma_length T)
    set g : ℝ := (gamma T : ℝ)
    set d : ℝ := delta T
    have hy : 1 ≤ g / d := (one_le_div (by linarith)).2 hδγ
    obtain ⟨b, hb, b1, b2⟩ := choose_b hy
    have hm := h α T h0 b hb
    have hlg : 1 ≤ ell T.length g := by
      unfold ell; have := Real.log_nonneg ((one_le_div (by linarith : 0 < g)).2 hγn); linarith
    have hn : (0:ℝ) < T.length := by linarith
    have hld : ell T.length d = ell T.length g + Real.log (g / d) := by
      unfold ell
      rw [Real.log_div hn.ne' (by linarith), Real.log_div hn.ne' (by linarith),
        Real.log_div (by linarith) (by linarith)]
      ring
    have hl0 : 0 ≤ Real.log (g / d) := Real.log_nonneg hy
    have hL : 0 < Real.log (2 + g / d) := Real.log_pos (by linarith)
    refine hm.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [← mul_div_assoc, le_div_iff₀ hL, add_mul]
    have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hA : 0 ≤ g * ell T.length g := by positivity
    have t1 : g * ell T.length g / b * Real.log (2 + g / d) ≤ 13 * (g * ell T.length g) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb0]; nlinarith
    have t2 : (((3:ℝ) / 2) ^ b) ^ 8 * (d * ell T.length d) * Real.log (2 + g / d) ≤
        657 * 16 * (g * ell T.length g) := by
      have h1 : ell T.length d ≤ ell T.length g * (1 + Real.log (g / d)) := by rw [hld]; nlinarith
      calc _ ≤ (((3:ℝ) / 2) ^ b) ^ 8 * (d * (ell T.length g * (1 + Real.log (g / d)))) *
            Real.log (2 + g / d) := by gcongr
        _ = ((((3:ℝ) / 2) ^ b) ^ 8 * ((1 + Real.log (g / d)) * Real.log (2 + g / d))) *
            (d * ell T.length g) := by ring
        _ ≤ (657 * 16 * (g / d)) * (d * ell T.length g) :=
            mul_le_mul_of_nonneg_right b2 (by positivity)
        _ = _ := by field_simp
    linarith
  refine ⟨C * 11000 * 242, fun α T h0 => ⟨?_, ?_⟩⟩
  · have h1 := first α T h0
    have h2 : 0 ≤ C * 11000 * (gamma T * ell T.length (gamma T) / Real.log (2 + gamma T / delta T)) :=
      le_trans (by positivity) h1
    linarith
  · refine (first α T h0).trans ?_
    have hδ := one_delta h0
    have hδγ := delta_le_gamma T
    have hγn : (gamma T : ℝ) ≤ T.length := Nat.cast_le.2 (gamma_length T)
    have hge := gamma_le_delta h0
    set g : ℝ := (gamma T : ℝ)
    set d : ℝ := delta T
    have hn : (0:ℝ) < T.length := by linarith
    have hy : 1 ≤ g / d := (one_le_div (by linarith)).2 hδγ
    have hlg : 1 ≤ ell T.length g := by
      unfold ell; have := Real.log_nonneg ((one_le_div (by linarith : 0 < g)).2 hγn); linarith
    have hlgd : ell T.length g ≤ ell T.length d := by
      unfold ell
      have : Real.log (T.length / g) ≤ Real.log (T.length / d) :=
        Real.log_le_log (div_pos hn (by linarith)) (div_le_div_of_nonneg_left hn.le (by linarith) hδγ)
      linarith
    set L := ell T.length d
    have hL1 : 1 ≤ L := hlg.trans hlgd
    set y := g / d with hyd
    have hgy : g = d * y := by rw [hyd]; field_simp
    have hyL : y ≤ 240 * L := by rw [hyd, div_le_iff₀ (by linarith)]; linarith
    have hanti := Real.log_div_self_antitoneOn
      (show (2 + y) ∈ {x : ℝ | Real.exp 1 ≤ x} by
        have := Real.exp_one_lt_d9; show Real.exp 1 ≤ 2 + y; linarith)
      (show (2 + 240 * L) ∈ {x : ℝ | Real.exp 1 ≤ x} by
        have := Real.exp_one_lt_d9; show Real.exp 1 ≤ 2 + 240 * L; linarith) (by linarith)
    simp only at hanti
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hanti
    have p1 : 0 < Real.log (2 + y) := Real.log_pos (by linarith)
    have p2 : 0 < Real.log (2 + L) := Real.log_pos (by linarith)
    have p3 : Real.log (2 + L) ≤ Real.log (2 + 240 * L) := Real.log_le_log (by linarith) (by linarith)
    have key : y * Real.log (2 + L) ≤ 242 * L * Real.log (2 + y) := by
      calc y * Real.log (2 + L) ≤ (2 + y) * Real.log (2 + 240 * L) :=
            mul_le_mul (by linarith) p3 p2.le (by linarith)
        _ ≤ Real.log (2 + y) * (2 + 240 * L) := by linarith
        _ ≤ Real.log (2 + y) * (242 * L) := mul_le_mul_of_nonneg_left (by linarith) p1.le
        _ = _ := by ring
    rw [mul_assoc (C * 11000)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ p1 p2]
    calc g * ell T.length g * Real.log (2 + L) ≤ g * L * Real.log (2 + L) := by gcongr
      _ = d * L * (y * Real.log (2 + L)) := by rw [hgy]; ring
      _ ≤ d * L * (242 * L * Real.log (2 + y)) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring

end Grammar
