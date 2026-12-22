import Grammar.Fam

/-! # The choice of `b` and the three bounds -/

namespace Grammar

/-- the choice of `b` -/
theorem choose_b2 {y : ℝ} (hy : 1 ≤ y) : ∃ b : ℕ, 2 ≤ b ∧ Real.log (2 + y) ≤ 16 * b ∧
    (((3:ℝ) / 2) ^ b) ^ 10 * ((1 + Real.log y) * Real.log (2 + y)) ≤ 3326 * 16 * y ∧ ((3:ℝ) / 2) ^ b ≤ 9 / 4 * y := by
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
  set c := 20 * Real.log (3/2) with hc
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
  refine ⟨max 2 ⌊Real.log y / c⌋₊, le_max_left _ _, ?_, ?_, ?_⟩
  · have h1 := Nat.lt_floor_add_one (Real.log y / c)
    have h2 : ((⌊Real.log y / c⌋₊ : ℕ) : ℝ) ≤ ((max 2 ⌊Real.log y / c⌋₊ : ℕ) : ℝ) :=
      Nat.cast_le.2 (le_max_right _ _)
    have h3 : (2:ℝ) ≤ ((max 2 ⌊Real.log y / c⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 _
    rw [div_lt_iff₀ hc0] at h1
    have h4 : c ≤ 10 := by linarith
    have h5 : Real.log y ≤ (((max 2 ⌊Real.log y / c⌋₊ : ℕ) : ℝ) + 1) * 10 := by
      refine h1.le.trans (mul_le_mul (by linarith) h4 hc0.le (by linarith))
    linarith
  · have hB : (((3:ℝ) / 2) ^ (max 2 ⌊Real.log y / c⌋₊)) ^ 10 ≤ 3326 * w ^ 2 := by
      rcases max_choice 2 ⌊Real.log y / c⌋₊ with h | h <;> rw [h]
      · have : (((3:ℝ) / 2) ^ 2) ^ 10 ≤ 3326 := by norm_num
        linarith
      · have h1 : ((⌊Real.log y / c⌋₊ : ℕ) : ℝ) ≤ Real.log y / c := Nat.floor_le (by positivity)
        rw [le_div_iff₀ hc0] at h1
        have h2 : (((3:ℝ) / 2) ^ ⌊Real.log y / c⌋₊) ^ 10 ≤ w ^ 2 := by
          rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Real.log_pow]
          push_cast
          linarith
        linarith
    calc _ ≤ 3326 * w ^ 2 * (16 * w ^ 2) := by
          refine mul_le_mul hB hprod ?_ (by positivity)
          exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
      _ = _ := by rw [← hw4]; ring
  · rcases max_choice 2 ⌊Real.log y / c⌋₊ with h | h <;> rw [h]
    · linarith
    · have h1 : ((⌊Real.log y / c⌋₊ : ℕ) : ℝ) ≤ Real.log y / c := Nat.floor_le (by positivity)
      rw [le_div_iff₀ hc0] at h1
      have h2 : ((3:ℝ) / 2) ^ ⌊Real.log y / c⌋₊ ≤ y := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
        have : 0 ≤ ((⌊Real.log y / c⌋₊ : ℕ) : ℝ) * Real.log (3/2) := by positivity
        linarith
      linarith

theorem smallest_le_length {α : Type} {T : List α} (h0 : T ≠ []) : smallest T ≤ T.length := by
  refine Nat.sInf_le ⟨[T.map Sum.inl], ⟨fun i r hr => ?_, ?_⟩, by simp [size]⟩
  · obtain ⟨-, rfl⟩ : i = 0 ∧ T.map Sum.inl = r := by
      rcases i with _ | i
      · simpa using hr
      · simp at hr
    exact ⟨by simpa using h0, fun j hj => by simp at hj⟩
  · simp [values, symbol, List.flatMap_map]

/-- `x (1 + ln (n/x))` grows -/
theorem ell_mono {n : ℕ} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ n) : x * ell n x ≤ y * ell n y := by
  have hy0 : 0 < y := by linarith
  have hn : (0:ℝ) < n := by linarith
  unfold ell
  rw [Real.log_div hn.ne' hx.ne', Real.log_div hn.ne' hy0.ne']
  have h1 : Real.log y - Real.log x ≤ y / x - 1 := by
    rw [← Real.log_div hy0.ne' hx.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have h2 : x * (Real.log y - Real.log x) ≤ y - x := by
    calc _ ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hx.le
      _ = _ := by field_simp
  have h3 : 0 ≤ Real.log n - Real.log y := by
    have := Real.log_le_log hy0 hy; linarith
  nlinarith

/-- the bound for one string -/
def Bd (T : List ℕ) (C S : ℝ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → ((3:ℝ) / 2) ^ b ≤ 9 / 4 * T.length → ∀ h : ℝ, HB T h → 1 ≤ h → (gamma T : ℝ) ≤ 240 * h →
    S ≤ C * (gamma T * ell T.length (gamma T) / b + (((3:ℝ) / 2) ^ b) ^ 10 * h)

theorem bound_gamma {T : List ℕ} (h0 : T ≠ []) {C S : ℝ} (hC : 0 < C) (h : Bd T C S) :
    S ≤ C * 107000 * (gamma T * ell T.length (gamma T) / Real.log (2 + gamma T / delta T)) := by
  have hδ := one_delta h0
  have hδγ := delta_le_gamma T
  have hγn : (gamma T : ℝ) ≤ T.length := Nat.cast_le.2 (gamma_length T)
  set g : ℝ := (gamma T : ℝ)
  set d : ℝ := delta T
  have hy : 1 ≤ g / d := (one_le_div (by linarith)).2 hδγ
  obtain ⟨b, hb, b1, b2, b3⟩ := choose_b2 hy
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
  have hld1 : 1 ≤ ell T.length d := by rw [hld]; linarith
  have hm := h b hb (b3.trans (by
      have : g / d ≤ g := div_le_self (by linarith) hδ
      linarith)) _ (hb_delta h0) (by nlinarith) (by have := gamma_le_delta h0; nlinarith)
  refine hm.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [← mul_div_assoc, le_div_iff₀ hL, add_mul]
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hA : 0 ≤ g * ell T.length g := by positivity
  have t1 : g * ell T.length g / b * Real.log (2 + g / d) ≤ 16 * (g * ell T.length g) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb0]; nlinarith
  have t2 : (((3:ℝ) / 2) ^ b) ^ 10 * (d * ell T.length d) * Real.log (2 + g / d) ≤
      3326 * 16 * (g * ell T.length g) := by
    have h1 : ell T.length d ≤ ell T.length g * (1 + Real.log (g / d)) := by rw [hld]; nlinarith
    calc _ ≤ (((3:ℝ) / 2) ^ b) ^ 10 * (d * (ell T.length g * (1 + Real.log (g / d)))) *
          Real.log (2 + g / d) := by gcongr
      _ = ((((3:ℝ) / 2) ^ b) ^ 10 * ((1 + Real.log (g / d)) * Real.log (2 + g / d))) *
          (d * ell T.length g) := by ring
      _ ≤ (3326 * 16 * (g / d)) * (d * ell T.length g) :=
          mul_le_mul_of_nonneg_right b2 (by positivity)
      _ = _ := by field_simp
  linarith

theorem bound_delta {T : List ℕ} (h0 : T ≠ []) {C S : ℝ} (hC : 0 < C) (h : Bd T C S) :
    S ≤ C * 107000 * 242 * (delta T * ell T.length (delta T) ^ 2 / Real.log (2 + ell T.length (delta T))) := by
  refine (bound_gamma h0 hC h).trans ?_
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
  rw [mul_assoc (C * 107000)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_div_assoc, div_le_div_iff₀ p1 p2]
  calc g * ell T.length g * Real.log (2 + L) ≤ g * L * Real.log (2 + L) := by gcongr
    _ = d * L * (y * Real.log (2 + L)) := by rw [hgy]; ring
    _ ≤ d * L * (242 * L * Real.log (2 + y)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

theorem bound_g {T : List ℕ} (h0 : T ≠ []) {C S : ℝ} (hC : 0 < C) (h : Bd T C S) :
    S ≤ C * 107000 * (smallest T * ell T.length (smallest T) / Real.log (2 + ell T.length (smallest T))) := by
  have hγ : (1:ℝ) ≤ gamma T := (one_delta h0).trans (delta_le_gamma T)
  have hγ2 : (gamma T : ℝ) ≤ 2 * smallest T := by exact_mod_cast gamma_le_g h0
  have hγn : (gamma T : ℝ) ≤ T.length := Nat.cast_le.2 (gamma_length T)
  have hg1 : (1:ℝ) ≤ smallest T := by
    have : 0 < smallest T := by
      by_contra hcon
      rw [Nat.eq_zero_of_not_pos hcon] at hγ2; norm_num at hγ2; rw [hγ2] at hγ; norm_num at hγ
    exact_mod_cast this
  have hgn : (smallest T : ℝ) ≤ T.length := by exact_mod_cast smallest_le_length h0
  have hb0 := hb_g h0
  set g : ℝ := (smallest T : ℝ)
  set x : ℝ := (gamma T : ℝ)
  have hn : (0:ℝ) < T.length := by linarith
  have hl0 : 0 ≤ Real.log (T.length / g) := Real.log_nonneg ((one_le_div (by linarith)).2 hgn)
  have hl1 : 1 ≤ ell T.length g := by unfold ell; linarith
  have hln : ell T.length g ≤ T.length := by
    unfold ell
    have h1 : Real.log (T.length / g) ≤ Real.log T.length :=
      Real.log_le_log (by positivity) (div_le_self hn.le hg1)
    have := Real.log_le_sub_one_of_pos hn
    linarith
  have hx : x * ell T.length x ≤ 2 * (g * ell T.length g) := by
    by_cases h2 : 2 * g ≤ T.length
    · refine (ell_mono (by linarith) hγ2 h2).trans ?_
      have : ell T.length (2 * g) ≤ ell T.length g := by
        unfold ell
        have := Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hn.le (by linarith : 0 < g) (by linarith : g ≤ 2 * g))
        linarith
      nlinarith
    · refine (ell_mono (by linarith) hγn le_rfl).trans ?_
      have : ell T.length (T.length : ℝ) = 1 := by unfold ell; rw [div_self hn.ne', Real.log_one, add_zero]
      rw [this]; nlinarith
  obtain ⟨b, hb, b1, b2, b3⟩ := choose_b2 hl1
  have hm := h b hb (b3.trans (by linarith)) g hb0 hg1 (by linarith)
  refine hm.trans ?_
  set L := ell T.length g
  have hL : 0 < Real.log (2 + L) := Real.log_pos (by linarith)
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hl1
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [← mul_div_assoc, le_div_iff₀ hL, add_mul]
  have hbp : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hA : 0 ≤ g * L := by positivity
  have t1 : x * ell T.length x / b * Real.log (2 + L) ≤ 32 * (g * L) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hbp]
    calc _ ≤ 2 * (g * L) * (16 * b) := mul_le_mul hx b1 hL.le (by positivity)
      _ = _ := by ring
  have t2 : (((3:ℝ) / 2) ^ b) ^ 10 * g * Real.log (2 + L) ≤ 3326 * 16 * (g * L) := by
    have h5 : 0 ≤ (((3:ℝ) / 2) ^ b) ^ 10 * (Real.log L * Real.log (2 + L)) := by positivity
    have h6 : (((3:ℝ) / 2) ^ b) ^ 10 * Real.log (2 + L) ≤ 3326 * 16 * L := by
      refine le_trans ?_ b2
      have : (((3:ℝ) / 2) ^ b) ^ 10 * ((1 + Real.log L) * Real.log (2 + L)) =
        (((3:ℝ) / 2) ^ b) ^ 10 * Real.log (2 + L) + (((3:ℝ) / 2) ^ b) ^ 10 * (Real.log L * Real.log (2 + L)) := by ring
      linarith
    calc _ = (((3:ℝ) / 2) ^ b) ^ 10 * Real.log (2 + L) * g := by ring
      _ ≤ 3326 * 16 * L * g := mul_le_mul_of_nonneg_right h6 (by linarith)
      _ = _ := by ring
  linarith

end Grammar
