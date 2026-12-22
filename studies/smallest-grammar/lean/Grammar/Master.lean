import Grammar.Costs

/-! # The bound for every `b` -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type}

theorem base_avail (D : Data α) : Avail 0 (BW D 0) := by
  refine avail_letters.mono le_rfl ?_
  rintro w ⟨x, l, h, -, -, rfl⟩
  have h1 := h.1
  have : l = 1 := by
    by_contra hne
    exact h.2.2.2 1 (by omega) (by omega) (cut_zero _)
  subst this
  exact ⟨D.t x, by simp [wd]⟩

theorem last_arith {S A Y E B g Kg : ℝ} (hK : 0 ≤ Kg) (hA : 0 ≤ A) (hY : 0 ≤ Y) (r1 : B ^ 6 * E ≤ Y)
    (r2 : B ^ 2 * E ≤ Y) (r3 : 19 * B + 1 ≤ 20 * Y) (r4 : g ≤ 240 * Y)
    (t : S ≤ 24 * E * (148877 * B ^ 6) + 27 * B ^ 2 * (2040 * E) +
      (2 ^ 33 * (1200 * (4 * g + 8 * A)) + 26 * (Kg * 24 * A)) + 19 * B + 1) :
    S ≤ (2 ^ 33 * 1200 * 960 + 2 ^ 33 * 1200 * 8 + 26 * (Kg * 24) + 24 * 148877 + 27 * 2040 + 20) *
      (A + Y) := by
  have u2 : 0 ≤ Kg * Y := by positivity
  have e1 : 24 * E * (148877 * B ^ 6) = 24 * 148877 * (B ^ 6 * E) := by ring
  have e2 : 27 * B ^ 2 * (2040 * E) = 27 * 2040 * (B ^ 2 * E) := by ring
  have e3 : 26 * (Kg * 24 * A) = 624 * (Kg * A) := by ring
  have e4 : (2 ^ 33 * 1200 * 960 + 2 ^ 33 * 1200 * 8 + 26 * (Kg * 24) + 24 * 148877 + 27 * 2040 + 20) *
      (A + Y) = (2 ^ 33 * 1200 * 960 + 2 ^ 33 * 1200 * 8 + 24 * 148877 + 27 * 2040 + 20) * A +
      (2 ^ 33 * 1200 * 960 + 2 ^ 33 * 1200 * 8 + 24 * 148877 + 27 * 2040 + 20) * Y +
      624 * (Kg * A) + 624 * (Kg * Y) := by ring
  rw [e1, e2, e3] at t
  rw [e4]
  norm_num at t ⊢
  linarith

set_option maxHeartbeats 1600000 in
theorem master : ∃ C : ℝ, 0 < C ∧ ∀ (α : Type) (T : List α), T ≠ [] → ∀ b : ℕ, 2 ≤ b →
    (smallest T : ℝ) ≤ C * (gamma T * ell T.length (gamma T) / b +
      (((3:ℝ) / 2) ^ b) ^ 8 * (delta T * ell T.length (delta T))) := by
  have hKg : 0 < Kg := by unfold Kg; positivity
  refine ⟨2 ^ 33 * 1200 * 960 + 2 ^ 33 * 1200 * 8 + 26 * (Kg * 24) + 24 * 148877 + 27 * 2040 + 20,
    by positivity, fun α T h0 b hb => ?_⟩
  set B : ℝ := ((3:ℝ) / 2) ^ b with hB
  have hn : 0 < T.length := List.length_pos_iff.2 h0
  have hn' : (1:ℝ) ≤ T.length := by exact_mod_cast hn
  have hB94 : 9 / 4 ≤ B := by
    calc (9/4:ℝ) = (3/2) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb
  have hBb : (b:ℝ) / 2 ≤ B := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / 2 by norm_num) b
    rw [show (1:ℝ) + 1 / 2 = 3 / 2 by norm_num] at this
    linarith
  obtain ⟨V, V1, V2⟩ := exists_nat_pow_near hn' (show 1 < B by linarith)
  have hV : ∀ v', B ^ v' ≤ (T.length : ℝ) → v' ≤ V := by
    intro v' h
    by_contra hcon
    have := pow_le_pow_right₀ (show 1 ≤ B by linarith) (show V + 1 ≤ v' by omega)
    linarith
  -- the data
  let D₀ : Data α := ⟨fun i => T.getD i.toNat (T.head h0), T.length, fun j => ⌊((3:ℝ) / 2) ^ j⌋₊,
    fun _ _ => 0⟩
  have hD₀ : Scaled D₀ := fun j => rfl
  have hT₀ : Text D₀ T := ⟨rfl, fun i hi => by simp [D₀, List.getD_eq_getElem?_getD, hi]⟩
  have hbV : ∀ j, j < b * V → ((3:ℝ) / 2) ^ j ≤ T.length := by
    intro j hj
    refine le_trans ?_ V1
    rw [hB, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hj.le
  obtain ⟨ρ, hρ⟩ := long_groups hD₀ hT₀ h0 (b * V) (fun j hj => by
    have := hbV j hj; show _ ≤ 3 / 2 * (T.length : ℝ); linarith)
  set D : Data α := D₀.w ρ
  have hD : Scaled D := hD₀
  have hT : Text D T := hT₀
  -- parameters
  set γ : ℝ := (gamma T : ℝ)
  set δ : ℝ := delta T
  have hδ := one_delta h0
  have hγ : 1 ≤ γ := hδ.trans (delta_le_gamma T)
  have hγn : γ ≤ T.length := Nat.cast_le.2 (gamma_length T)
  have hδn : δ ≤ T.length := delta_length T
  set E := δ * ell T.length δ with hE
  have hlδ : 1 ≤ ell T.length δ := by
    unfold ell; have := Real.log_nonneg ((one_le_div (by linarith : 0 < δ)).2 hδn); linarith
  have hlγ : 1 ≤ ell T.length γ := by
    unfold ell; have := Real.log_nonneg ((one_le_div (by linarith : 0 < γ)).2 hγn); linarith
  have hE1 : 1 ≤ E := by nlinarith
  have hγE : γ ≤ 240 * E := gamma_le_delta h0
  let m : ℕ → ℕ := fun v => ⌈B ^ 2 * B ^ v⌉₊
  have hBv : ∀ v, 1 ≤ B ^ v := fun v => one_le_pow₀ (by linarith)
  have hB2 : 5 ≤ B ^ 2 := by nlinarith
  have hm : ∀ v, B ^ 2 * B ^ v ≤ m v := fun v => Nat.le_ceil _
  have hm' : ∀ v, (m v : ℝ) ≤ 2 * B ^ 2 * B ^ v := fun v => by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ B ^ 2 * B ^ v by positivity)).le
    have h2 : 1 ≤ B ^ 2 * B ^ v := by nlinarith [hBv v]
    show ((⌈B ^ 2 * B ^ v⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hmp : ∀ v, 0 < m v := fun v => Nat.ceil_pos.2 (by positivity)
  choose I i1 i2 i3 using fun v => cover h0 (hmp v)
  set K := ⌈B⌉₊
  set R := ⌈52 * B ^ 2⌉₊
  set R' := ⌈18 * B⌉₊
  have hK : B ≤ K := Nat.le_ceil _
  have hK' : (K:ℝ) ≤ 2 * B := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ B by linarith)).le; linarith
  have hR : (R:ℝ) ≤ 53 * B ^ 2 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 52 * B ^ 2 by positivity)).le; linarith
  have hR' : (R':ℝ) ≤ 19 * B := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * B by linarith)).le; linarith
  let P := Pairs D hD (b * V)
  let cP : ℕ × List (α × ℕ) → ℕ := fun x => R' + K * K * (Nat.log K (mex D x.1 x.2) + 1)
  let ck : ℕ → ℕ := fun v =>
    ∑ w ∈ (bw_finite hD (2 * (b * (v + 1)))).toFinset, kap D b B K V I m (v, w)
  have all : ∀ v, v ≤ V → Avail (∑ i ∈ range v, ((I i).card * R ^ 3 +
      ∑ x ∈ P.filter (fun x => x.1 / b = i), cP x + ck i)) (BW D (2 * (b * v))) := by
    intro v
    induction v with
    | zero => intro _; simpa using base_avail D
    | succ v ih =>
      intro hv
      have := step hD hT hb hB hK (i3 v) (hm v) (hm' v) (Nat.le_ceil _) (Nat.le_ceil _) hV
        (show v < V by omega) (ih (by omega))
      refine this.mono ?_ subset_rfl
      rw [sum_range_succ, add_assoc, add_assoc, add_assoc]
  -- the start rule
  have hq : ((3:ℝ) / 2) ^ (2 * (b * V) / 2) = B ^ V := by
    rw [show 2 * (b * V) / 2 = b * V by omega, pow_mul]
  have hlast : Made (BW D (2 * (b * V))) R' T := by
    have h1 := row_len hD (q := 2 * (b * V)) (a := 0) (b := T.length) (N := R')
      (cut_out (Or.inl le_rfl) _) (cut_out (Or.inr le_rfl) _) (by omega) le_rfl le_rfl (by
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
      rfl
    rwa [h2] at h1
  obtain ⟨parts, p1, p2, p3, p4⟩ := hlast
  have hav := (all V le_rfl).add parts p1 p2
  rw [p3] at hav
  have hfin := hav.smallest_le (Set.mem_insert _ _)
  -- the sums
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul] at hfin
  have hPf : ∑ i ∈ range V, ∑ x ∈ P.filter (fun x => x.1 / b = i), cP x = ∑ x ∈ P, cP x := by
    refine sum_fiberwise_of_maps_to (fun x hx => ?_) _
    obtain ⟨j, hj, h1⟩ := mem_biUnion.1 (mem_filter.1 hx).1
    obtain ⟨X, -, rfl⟩ := mem_image.1 h1
    exact mem_range.2 (Nat.div_lt_of_lt_mul (mem_range.1 hj))
  rw [hPf] at hfin
  have s1 : ∑ i ∈ range V, ((I i).card : ℝ) ≤ 24 * E := by
    refine cover_sum h0 (β := B) (by linarith) V _ (fun i _ => i1 i) (fun i _ => (i2 i).trans ?_)
      (fun i hi => (pow_le_pow_right₀ (by linarith) hi.le).trans V1)
    have : B ^ i ≤ m i := by have := hm i; nlinarith [hBv i]
    have h2 := hBv i
    gcongr
  have s2 : ((∑ x ∈ P, cP x : ℕ) : ℝ) ≤ 27 * B ^ 2 * (2040 * E) := by
    have h1 := exponents hD hT h0 P (fun x hx => (mem_filter.1 hx).2)
    push_cast at h1 ⊢
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have he : 2 ^ 14 ≤ mex D x.1 x.2 := (mem_filter.1 hx).2
    have l1 : 14 ≤ Nat.log 2 (mex D x.1 x.2) := Nat.le_log_of_pow_le (by norm_num) he
    have hK2 : 2 ≤ K := by
      have : (2:ℝ) ≤ K := by linarith
      exact_mod_cast this
    have l2 : Nat.log K (mex D x.1 x.2) ≤ Nat.log 2 (mex D x.1 x.2) :=
      Nat.log_anti_left (by norm_num) hK2
    have l3 : ((Nat.log K (mex D x.1 x.2) + 1 : ℕ) : ℝ) ≤ 2 * Nat.log 2 (mex D x.1 x.2) := by
      exact_mod_cast (by omega : Nat.log K (mex D x.1 x.2) + 1 ≤ 2 * Nat.log 2 (mex D x.1 x.2))
    have l4 : (14:ℝ) ≤ Nat.log 2 (mex D x.1 x.2) := by exact_mod_cast l1
    set L : ℝ := (Nat.log 2 (mex D x.1 x.2) : ℝ)
    have l5 : (K:ℝ) * K ≤ 4 * B ^ 2 := by nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
    show ((R' + K * K * (Nat.log K (mex D x.1 x.2) + 1) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have l6 : (K:ℝ) * K * ((Nat.log K (mex D x.1 x.2) + 1 : ℕ) : ℝ) ≤ 4 * B ^ 2 * (2 * L) :=
      mul_le_mul l5 l3 (by positivity) (by positivity)
    have l7 : (R':ℝ) ≤ 19 * B ^ 2 * L := by nlinarith
    linarith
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
        show _ ≤ 3 / 2 * (T.length : ℝ); linarith)
      rw [e] at h2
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
  have s4 : ∑ j ∈ range (b * V), Kg * M T.length γ j / B ≤ Kg * 24 * (γ * ell T.length γ / b) := by
    have h1 := geo (g := γ) (β := 3 / 2) (y := 3 * T.length) (by linarith) le_rfl (by linarith) (b * V)
    have h2 : Real.log (3 * T.length / γ) / Real.log (3/2) ≤ 8 * ell T.length γ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h3 : γ * (4 + Real.log (3 * T.length / γ) / Real.log (3/2)) ≤ 12 * (γ * ell T.length γ) := by
      nlinarith
    have h4 : ∑ j ∈ range (b * V), Kg * M T.length γ j / B =
        Kg / B * ∑ j ∈ range (b * V), min γ (3 * T.length / (3 / 2) ^ j) := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; unfold M; ring
    rw [h4]
    calc _ ≤ Kg / B * (12 * (γ * ell T.length γ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
      _ ≤ _ := by
        have h5 : 1 / B ≤ 2 / b := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        have h6 : 0 ≤ Kg * 12 * (γ * ell T.length γ) := by positivity
        calc _ = Kg * 12 * (γ * ell T.length γ) * (1 / B) := by ring
          _ ≤ Kg * 12 * (γ * ell T.length γ) * (2 / b) := mul_le_mul_of_nonneg_left h5 h6
          _ = _ := by ring
  have s5 := kap_sum (V := V) (K := K) (I := I) (m := m) hD (by omega) hB
    (fun j => Kg * M T.length γ j / B) (fun j hj => hρ B (by linarith) j hj)
  have hfin' := (Nat.cast_le (α := ℝ)).2 hfin
  push_cast at hfin' s2 s5
  have hR3 : (R:ℝ) ^ 3 ≤ 148877 * B ^ 6 := by
    calc (R:ℝ) ^ 3 ≤ (53 * B ^ 2) ^ 3 := by gcongr
      _ = _ := by ring
  have p1 : (∑ i ∈ range V, ((I i).card : ℝ)) * (R:ℝ) ^ 3 ≤ 24 * E * (148877 * B ^ 6) :=
    mul_le_mul s1 hR3 (by positivity) (by positivity)
  have hB1 : 1 ≤ B := by linarith
  have q1 : B ^ 6 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
  have q2 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
  have q3 : B ^ 1 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
  have q0 : 1 ≤ B ^ 8 := one_le_pow₀ hB1
  rw [pow_one] at q3
  set A := γ * ell T.length γ / b with hA
  have hA0 : 0 ≤ A := by positivity
  set Y := B ^ 8 * E with hY
  have hY0 : 0 ≤ Y := by positivity
  have r1 : B ^ 6 * E ≤ Y := by nlinarith
  have r2 : B ^ 2 * E ≤ Y := by nlinarith
  have r3 : 19 * B + 1 ≤ 20 * Y := by nlinarith
  have r4 : γ ≤ 240 * Y := by nlinarith
  have r5 : γ * (4 + 8 * ell T.length γ / b) = 4 * γ + 8 * A := by rw [hA]; ring
  rw [r5] at s3
  have t1 : (smallest T : ℝ) ≤ 24 * E * (148877 * B ^ 6) + 27 * B ^ 2 * (2040 * E) +
      (2 ^ 33 * (1200 * (4 * γ + 8 * A)) + 26 * (Kg * 24 * A)) + 19 * B + 1 := by
    have : (2:ℝ) ^ 33 * ∑ v ∈ range (V + 1), ((Wset D (2 * (b * v)) 1).ncard : ℝ) ≤
      2 ^ 33 * (1200 * (4 * γ + 8 * A)) := mul_le_mul_of_nonneg_left s3 (by positivity)
    have hp4 : ((parts.length : ℕ) : ℝ) ≤ R' := by exact_mod_cast p4
    simp only [ck] at hfin'
    push_cast at hfin'
    linarith
  exact last_arith hKg.le hA0 hY0 r1 r2 r3 r4 t1

end Grammar.Parts
