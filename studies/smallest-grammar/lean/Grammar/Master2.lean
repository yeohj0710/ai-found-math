import Grammar.Stage2

/-! # The size of the grammar of the program for every `b` -/

open Classical Finset

namespace Grammar.Parts

theorem two_le_B {b : ℕ} (hb : 2 ≤ b) : (9:ℝ) / 4 ≤ ((3:ℝ) / 2) ^ b := by
  calc (9/4:ℝ) = (3/2) ^ 2 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb

/-- covers for the stages -/
theorem stage_covers {T : List ℕ} {h B : ℝ} (hh : HB T h) (hB : 9 / 4 ≤ B) {V : ℕ} (hV : B ^ V ≤ T.length)
    {m : ℕ → ℕ} (hm : ∀ v, B ^ 2 * B ^ v ≤ m v) (hm' : ∀ v, (m v : ℝ) ≤ 2 * B ^ 2 * B ^ v) :
    ∃ I : ℕ → Finset (List ℕ), (∀ v, Covers T ⌈B ^ v⌉₊ (m v) (I v)) ∧
      ∑ v ∈ range V, ((I v).card : ℝ) ≤ 62 * h := by
  have hσ : ∀ v, 1 ≤ B ^ v := fun v => one_le_pow₀ (by linarith)
  have hB2 : 5 ≤ B ^ 2 := by nlinarith
  obtain ⟨I, i1, i2⟩ := hh (fun v => ⌈B ^ v⌉₊) m V 5
    (fun v => Nat.ceil_pos.2 (by linarith [hσ v]))
    (fun v => Nat.ceil_le.2 (by nlinarith [hσ v, hm v])) (fun v => by
      rcases v with _ | v
      · have h1 : 3 ≤ ⌈B ^ (0 + 1)⌉₊ := by
          rw [Nat.succ_le_iff, Nat.lt_ceil]; norm_num; linarith
        simp only [pow_zero, Nat.ceil_one]; omega
      · have h1 := (Nat.ceil_lt_add_one (show 0 ≤ B ^ (v + 1) by linarith [hσ (v + 1)])).le
        have h2 := Nat.le_ceil (B ^ (v + 1 + 1))
        have h3 : 9 / 4 ≤ B ^ (v + 1) := by rw [pow_succ]; nlinarith [hσ v]
        have h4 : 9 / 4 * B ^ (v + 1) ≤ B ^ (v + 1 + 1) := by rw [pow_succ B (v + 1)]; nlinarith
        have : (3:ℝ) * (⌈B ^ (v + 1)⌉₊ : ℕ) ≤ 2 * (⌈B ^ (v + 1 + 1)⌉₊ : ℕ) := by linarith
        exact_mod_cast this)
    (fun v hv => Nat.ceil_le.2 ((pow_le_pow_right₀ (by linarith) hv.le).trans hV)) (fun x => by
      -- all such indices lie in a window of length 5
      by_cases hne : ((range V).filter fun i => ⌈B ^ i⌉₊ ≤ x ∧ x ≤ 2 * m i).Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.1 hne]; simp
      set F := (range V).filter fun i => ⌈B ^ i⌉₊ ≤ x ∧ x ≤ 2 * m i
      have h1 := (mem_filter.1 (F.min'_mem hne)).2.2
      set i₀ := F.min' hne
      have h2 : F ⊆ Icc i₀ (i₀ + 4) := by
        intro i hi
        refine mem_Icc.2 ⟨F.min'_le i hi, ?_⟩
        by_contra hcon
        have h3 := Nat.ceil_le.1 (mem_filter.1 hi).2.1
        have h4 : B ^ (i₀ + 5) ≤ B ^ i := pow_le_pow_right₀ (by linarith) (by omega)
        have h5 := hm' i₀
        have h6 : (x:ℝ) ≤ 2 * (m i₀ : ℕ) := by exact_mod_cast h1
        have h7 : B ^ (i₀ + 5) = B ^ 3 * (B ^ 2 * B ^ i₀) := by ring
        have h8 : 5 ≤ B ^ 2 * B ^ i₀ := by nlinarith [hσ i₀]
        have h9 : 10 ≤ B ^ 3 := by nlinarith
        nlinarith
      exact (card_le_card h2).trans (by rw [Nat.card_Icc]; omega))
  exact ⟨I, i1, i2.trans (le_of_eq (by push_cast; ring))⟩

/-- covers for the exponents -/
theorem expo_covers {T : List ℕ} (h0 : T ≠ []) {h : ℝ} (hh : HB T h) :
    ∃ I : ℕ → Finset (List ℕ), (∀ i, Covers T (2 ^ i) (40 * 2 ^ i) (I i)) ∧
      ∑ i ∈ range (Nat.log 2 T.length + 1), ((I i).card : ℝ) ≤ 92 * h := by
  have hn : 0 < T.length := List.length_pos_iff.2 h0
  obtain ⟨I, i1, i2⟩ := hh (fun i => 2 ^ i) (fun i => 40 * 2 ^ i) (Nat.log 2 T.length + 1) 8
    (fun i => by positivity) (fun i => by omega) (fun i => by rw [pow_succ]; omega)
    (fun i hi => (Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ Nat.log 2 T.length)).trans
      (Nat.pow_log_le_self 2 (by omega))) (fun x => by
      by_cases hne : ((range (Nat.log 2 T.length + 1)).filter fun i => 2 ^ i ≤ x ∧ x ≤ 2 * (40 * 2 ^ i)).Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.1 hne]; simp
      set F := (range (Nat.log 2 T.length + 1)).filter fun i => 2 ^ i ≤ x ∧ x ≤ 2 * (40 * 2 ^ i)
      have h1 := (mem_filter.1 (F.min'_mem hne)).2.2
      set i₀ := F.min' hne
      have h2 : F ⊆ Icc i₀ (i₀ + 7) := by
        intro i hi
        refine mem_Icc.2 ⟨F.min'_le i hi, ?_⟩
        by_contra hcon
        have h3 := (mem_filter.1 hi).2.1
        have h4 : 2 ^ (i₀ + 8) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h5 : 2 ^ (i₀ + 8) = 256 * 2 ^ i₀ := by rw [pow_add]; ring
        have h6 : 0 < 2 ^ i₀ := by positivity
        omega
      exact (card_le_card h2).trans (by rw [Nat.card_Icc]; omega))
  exact ⟨I, i1, i2.trans (le_of_eq (by push_cast; ring))⟩

set_option maxHeartbeats 1600000 in
theorem master2 (Kc : ℝ) (hKc : 0 < Kc) : ∃ C : ℝ, 0 < C ∧ ∀ (T : List ℕ), T ≠ [] → ∀ (D : Data ℕ) (hD : Scaled D), Text D T →
    ∀ (b V K : ℕ) (m : ℕ → ℕ) (tb : ℕ → List (List ℕ × ℕ)) (co : ℕ → List (List ℕ × List (List ℕ))),
    Spec D hD b V K m tb co → 2 ≤ b →
    ((3:ℝ) / 2) ^ b ≤ K → (K:ℝ) ≤ 2 * ((3:ℝ) / 2) ^ b →
    (∀ v, (((3:ℝ) / 2) ^ b) ^ 2 * (((3:ℝ) / 2) ^ b) ^ v ≤ m v) →
    (∀ v, (m v : ℝ) ≤ 2 * (((3:ℝ) / 2) ^ b) ^ 2 * (((3:ℝ) / 2) ^ b) ^ v) →
    (∀ v, (((3:ℝ) / 2) ^ b) ^ v ≤ T.length ↔ v ≤ V) →
    (∀ j < b * V, ∀ B : ℝ, 0 < B → ∑ k ∈ (Icc 2 D.n).filter (fun k : ℕ => B < k),
        (k * B) * ((Grp D (2 * j + 1) k).ncard : ℝ) ≤ Kc * M D.n (gamma T) j / B) →
    ∀ h : ℝ, HB T h → 1 ≤ h → (gamma T : ℝ) ≤ 240 * h →
    (sz (sts K tb co V ++ [(T, best (sts K tb co V) T)]) : ℝ) ≤
      C * (gamma T * ell T.length (gamma T) / b + (((3:ℝ) / 2) ^ b) ^ 10 * h) := by
  refine ⟨?C, ?C0, fun T h0 D hD hT b V K m tb co hsp hb hK hK' hm hm'0 hVV hρ h hh hh1 hγh => ?_⟩
  case C => exact 2 ^ 34 * 1200 * 960 + 624 * Kc + 62 * 53 ^ 5 + 2 ^ 24
  case C0 => positivity
  set B : ℝ := ((3:ℝ) / 2) ^ b with hB
  have hn : 0 < T.length := List.length_pos_iff.2 h0
  have hn' : (1:ℝ) ≤ T.length := by exact_mod_cast hn
  have hB94 : 9 / 4 ≤ B := two_le_B hb
  have hBb : (b:ℝ) / 2 ≤ B := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / 2 by norm_num) b
    rw [show (1:ℝ) + 1 / 2 = 3 / 2 by norm_num] at this
    linarith
  have hDn : D.n = T.length := hT.1
  have V1 : B ^ V ≤ T.length := (hVV V).2 le_rfl
  have V2 : (T.length : ℝ) < B ^ (V + 1) := by
    by_contra hcon
    have := (hVV (V + 1)).1 (not_lt.1 hcon); omega
  have hV : ∀ v', B ^ v' ≤ (D.n : ℝ) → v' ≤ V := fun v' h => (hVV v').1 (by rwa [hDn] at h)
  have hbV : ∀ j, j < b * V → ((3:ℝ) / 2) ^ j ≤ T.length := by
    intro j hj
    refine le_trans ?_ V1
    rw [hB, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hj.le
  set γ : ℝ := (gamma T : ℝ)
  have hδ := one_delta h0
  have hγ : 1 ≤ γ := hδ.trans (delta_le_gamma T)
  have hγn : γ ≤ T.length := Nat.cast_le.2 (gamma_length T)
  have hlγ : 1 ≤ ell T.length γ := by
    unfold ell; have := Real.log_nonneg ((one_le_div (by linarith : 0 < γ)).2 hγn); linarith
  have hBv : ∀ v, 1 ≤ B ^ v := fun v => one_le_pow₀ (by linarith)
  have hB2 : 5 ≤ B ^ 2 := by nlinarith
  obtain ⟨I, i1, i2⟩ := stage_covers hh hB94 V1 hm hm'0
  obtain ⟨J, j1, j2⟩ := expo_covers h0 hh
  set R := ⌈52 * B ^ 2⌉₊
  set R' := ⌈18 * B⌉₊
  have hR : (R:ℝ) ≤ 53 * B ^ 2 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 52 * B ^ 2 by positivity)).le; linarith
  have hR' : (R':ℝ) ≤ 19 * B := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * B by linarith)).le; linarith
  let P := Pairs D hD (b * V)
  let cP : ℕ × List (ℕ × ℕ) → ℕ := fun x => (K * (Nat.log K (mex D x.1 x.2) + 1)) * (R' + 2)
  obtain ⟨g1, g2⟩ := all_stages hsp hT (R := R) (R' := R') hb hB hK i1 (fun v => by
      have h1 := (Nat.ceil_lt_add_one (show 0 ≤ B ^ v by linarith [hBv v])).le
      linarith [hBv v]) hm hm'0 (Nat.le_ceil _) (Nat.le_ceil _) hV V le_rfl
  -- the start rule
  have hq : ((3:ℝ) / 2) ^ (2 * (b * V) / 2) = B ^ V := by
    rw [show 2 * (b * V) / 2 = b * V by omega, pow_mul]
  have hlast : Made (BW D (2 * (b * V))) R' T := by
    have h1 := row_len hD (q := 2 * (b * V)) (a := 0) (b := T.length) (N := R')
      (cut_out (Or.inl le_rfl) _) (cut_out (Or.inr (by rw [hDn])) _) (by omega) le_rfl (by rw [hDn]) (by
        rw [hq]
        have : (((T.length : ℤ) - 0 : ℤ) : ℝ) / B ^ V ≤ B := by
          rw [div_le_iff₀ (by positivity)]
          push_cast
          rw [pow_succ] at V2; linarith
        have h3 : 18 * B ≤ R' := Nat.le_ceil _
        linarith)
    have h2 : wd D 0 ((T.length : ℤ) - 0).toNat = T := by
      have := hT.sub (a := 0) (k := T.length) (by omega)
      rw [show ((T.length : ℤ) - 0).toNat = T.length by omega]
      refine Eq.trans ?_ (this.symm.trans (by simp [Grammar.sub]))
      unfold wd; rfl
    rwa [h2] at h1
  have hfin : sz (sts K tb co V ++ [(T, best (sts K tb co V) T)]) ≤ sz (sts K tb co V) + R' := by
    have := best_le (hlast.mono g1 le_rfl)
    simp only [sz, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hfin2 := hfin.trans (Nat.add_le_add_right g2 _)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul] at hfin2
  have hPf : ∑ i ∈ range V, ∑ x ∈ P.filter (fun x => x.1 / b = i), cP x = ∑ x ∈ P, cP x := by
    refine sum_fiberwise_of_maps_to (fun x hx => ?_) _
    exact mem_range.2 (Nat.div_lt_of_lt_mul ((mem_pairs hD).1 hx).1)
  rw [hPf] at hfin2
  have s2 : ((∑ x ∈ P, cP x : ℕ) : ℝ) ≤ 80 * B ^ 2 * (1134 * (92 * h)) := by
    have h1 := exponents2 hD hT J j1 P (fun x hx => ((mem_pairs hD).1 hx).2.2)
    have h1' := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h1' ⊢
    have h2 : ∑ x ∈ P, (Nat.log 2 (mex D x.1 x.2) : ℝ) ≤ 1134 * (92 * h) := h1'.trans (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have he : 2 ^ 14 ≤ mex D x.1 x.2 := ((mem_pairs hD).1 hx).2.2
    have l1 : 14 ≤ Nat.log 2 (mex D x.1 x.2) := Nat.le_log_of_pow_le (by norm_num) he
    have hK2 : 2 ≤ K := by
      have : (2:ℝ) ≤ K := by linarith
      exact_mod_cast this
    have l2 : Nat.log K (mex D x.1 x.2) ≤ Nat.log 2 (mex D x.1 x.2) :=
      Nat.log_anti_left (by norm_num) hK2
    have l3 : ((Nat.log K (mex D x.1 x.2) + 1 : ℕ) : ℝ) ≤ 2 * Nat.log 2 (mex D x.1 x.2) := by
      exact_mod_cast (by omega : Nat.log K (mex D x.1 x.2) + 1 ≤ 2 * Nat.log 2 (mex D x.1 x.2))
    show (((K * (Nat.log K (mex D x.1 x.2) + 1)) * (R' + 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, Nat.cast_mul]
    set L : ℝ := (Nat.log 2 (mex D x.1 x.2) : ℝ)
    have l6 : (K:ℝ) * ((Nat.log K (mex D x.1 x.2) + 1 : ℕ) : ℝ) ≤ (2 * B) * (2 * L) :=
      mul_le_mul hK' l3 (by positivity) (by positivity)
    have l7 : ((R' + 2 : ℕ) : ℝ) ≤ 20 * B := by push_cast; linarith
    calc _ ≤ (2 * B) * (2 * L) * (20 * B) := mul_le_mul l6 l7 (by positivity) (by positivity)
      _ = _ := by ring
  have hlogs : Real.log (3 * T.length / γ) ≤ 2 * ell T.length γ := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
    have h4 := Real.log_nonneg ((one_le_div (by linarith : 0 < γ)).2 hγn)
    unfold ell; linarith
  have hlogs0 : 0 ≤ Real.log (3 * T.length / γ) :=
    Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
  have hl32 : (1:ℝ) / 4 ≤ Real.log (3/2) := by
    have h4 : 1 - (3/2:ℝ)⁻¹ ≤ Real.log (3/2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hb0 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have s3 : ∑ v ∈ range (V + 1), ((Wset D (2 * (b * v)) 1).ncard : ℝ) ≤
      1200 * (γ * (4 + 8 * ell T.length γ / b)) := by
    have h1 : ∀ v ∈ range (V + 1), ((Wset D (2 * (b * v)) 1).ncard : ℝ) ≤
        1200 * min γ (3 * T.length / B ^ v) := by
      intro v hv
      have e : 2 * (b * v) / 2 = b * v := by omega
      have h2 := wset_M hD hT h0 (2 * (b * v)) 1 (by
        rw [e, pow_mul]
        have := (pow_le_pow_right₀ (show 1 ≤ B by linarith)
          (show v ≤ V by have := mem_range.1 hv; omega)).trans V1
        rw [hDn]; linarith)
      rw [e, hDn] at h2
      unfold M at h2
      rw [pow_mul] at h2
      refine h2.trans (le_of_eq ?_)
      show 600 * (((1:ℕ) + 1 : ℝ) * min γ (3 * (T.length : ℝ) / B ^ v)) = _
      push_cast; ring
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((geo (g := γ) (β := B) (y := 3 * T.length) (by linarith)
      (by linarith) (by linarith) (V + 1)).trans ?_) (by norm_num)
    have hlB : (b:ℝ) / 4 ≤ Real.log B := by rw [hB, Real.log_pow]; nlinarith
    have : Real.log (3 * T.length / γ) / Real.log B ≤ 8 * ell T.length γ / b := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    gcongr
  have s4 : ∑ j ∈ range (b * V), Kc * M T.length γ j / B ≤ Kc * 24 * (γ * ell T.length γ / b) := by
    have h1 := geo (g := γ) (β := 3 / 2) (y := 3 * T.length) (by linarith) le_rfl (by linarith) (b * V)
    have h2 : Real.log (3 * T.length / γ) / Real.log (3/2) ≤ 8 * ell T.length γ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h3 : γ * (4 + Real.log (3 * T.length / γ) / Real.log (3/2)) ≤ 12 * (γ * ell T.length γ) := by
      nlinarith
    have h4 : ∑ j ∈ range (b * V), Kc * M T.length γ j / B =
        Kc / B * ∑ j ∈ range (b * V), min γ (3 * T.length / (3 / 2) ^ j) := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; unfold M; ring
    rw [h4]
    calc _ ≤ Kc / B * (12 * (γ * ell T.length γ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
      _ ≤ _ := by
        have h5 : 1 / B ≤ 2 / b := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        have h6 : 0 ≤ Kc * 12 * (γ * ell T.length γ) := by positivity
        calc _ = Kc * 12 * (γ * ell T.length γ) * (1 / B) := by ring
          _ ≤ Kc * 12 * (γ * ell T.length γ) * (2 / b) := mul_le_mul_of_nonneg_left h5 h6
          _ = _ := by ring
  have s5 := kap_sum (V := V) (K := K) (I := fun _ => ∅) (m := m) hD (by omega) hB
    (fun j => Kc * M T.length γ j / B) (fun j hj => by
      have := hρ j hj B (by linarith)
      rwa [hDn] at this ⊢)
  have s6 : ∑ i ∈ range V, ∑ w ∈ (bw_finite hD (2 * (b * (i + 1)))).toFinset, 1300 ≤
      1300 * ∑ v ∈ range (V + 1), (Wset D (2 * (b * v)) 1).ncard := by
    rw [sum_range_succ', mul_add, mul_sum]
    refine le_trans (sum_le_sum fun i _ => ?_) (Nat.le_add_right _ _)
    rw [sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card _ (bw_finite hD _)]
    exact Nat.mul_le_mul_left _ (bw_card hD _)
  have s7 := (Nat.cast_le (α := ℝ)).2 s6
  have hsplit : ∑ i ∈ range V, ∑ w ∈ (bw_finite hD (2 * (b * (i + 1)))).toFinset,
      (1300 + kap D b B K V (fun _ => ∅) m (i, w)) = (∑ i ∈ range V, ∑ w ∈ (bw_finite hD (2 * (b * (i + 1)))).toFinset, 1300) +
      ∑ i ∈ range V, ∑ w ∈ (bw_finite hD (2 * (b * (i + 1)))).toFinset, kap D b B K V (fun _ => ∅) m (i, w) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => sum_add_distrib
  rw [hsplit] at hfin2
  have hfin' := (Nat.cast_le (α := ℝ)).2 hfin2
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul] at hfin'
  rw [Nat.cast_mul] at s7
  have hR5 : ((R ^ 5 : ℕ) : ℝ) ≤ 53 ^ 5 * B ^ 10 := by
    push_cast
    calc (R:ℝ) ^ 5 ≤ (53 * B ^ 2) ^ 5 := by gcongr
      _ = _ := by ring
  have p1 : ((∑ i ∈ range V, (I i).card : ℕ) : ℝ) * ((R ^ 5 : ℕ) : ℝ) ≤ 62 * h * (53 ^ 5 * B ^ 10) :=
    mul_le_mul (by push_cast; exact i2) hR5 (by positivity) (by positivity)
  set W : ℝ := ∑ v ∈ range (V + 1), ((Wset D (2 * (b * v)) 1).ncard : ℝ) with hW
  have s7' : ((∑ v ∈ range (V + 1), (Wset D (2 * (b * v)) 1).ncard : ℕ) : ℝ) = W := by push_cast; rfl
  rw [s7'] at s7
  have hB1 : 1 ≤ B := by linarith
  have q2 : B ^ 2 ≤ B ^ 10 := pow_le_pow_right₀ hB1 (by norm_num)
  have q3 : B ^ 1 ≤ B ^ 10 := pow_le_pow_right₀ hB1 (by norm_num)
  have q0 : 1 ≤ B ^ 10 := one_le_pow₀ hB1
  rw [pow_one] at q3
  set A := γ * ell T.length γ / b with hA
  have hA0 : 0 ≤ A := by positivity
  set Y := B ^ 10 * h with hY
  have hY0 : 0 ≤ Y := by positivity
  have r2 : B ^ 2 * h ≤ Y := by nlinarith
  have r3 : 19 * B + 1 ≤ 20 * Y := by nlinarith
  have r4 : γ ≤ 240 * Y := by nlinarith
  have r5 : γ * (4 + 8 * ell T.length γ / b) = 4 * γ + 8 * A := by rw [hA]; ring
  rw [r5] at s3
  have r6 : 62 * h * (53 ^ 5 * B ^ 10) = 62 * 53 ^ 5 * Y := by rw [hY]; ring
  rw [r6] at p1
  have r7 : (0:ℝ) ≤ Kc * Y := by positivity
  have r8 : (0:ℝ) ≤ Kc * A := by positivity
  have r9 : Kc * 24 * A = 24 * (Kc * A) := by ring
  rw [r9] at s4
  have r10 : (2 ^ 34 * 1200 * 960 + 624 * Kc + 62 * 53 ^ 5 + 2 ^ 24) * (A + Y) =
      (2 ^ 34 * 1200 * 960 + 62 * 53 ^ 5 + 2 ^ 24) * (A + Y) + 624 * (Kc * A) + 624 * (Kc * Y) := by ring
  rw [r10]
  have r11 : 80 * B ^ 2 * (1134 * (92 * h)) = 8346240 * (B ^ 2 * h) := by ring
  rw [r11] at s2
  norm_num at s2 s3 s4 s5 s7 p1 hfin' ⊢
  linarith

end Grammar.Parts
