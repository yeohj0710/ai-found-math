import Grammar.ShortRow

/-! # Lemma 4.3 for covers with two pieces -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α} {T : List α}

/-- a long run is seen in a listed string -/
theorem Run.seen2 (hD : Scaled D) (hT : Text D T) {t : ℕ} {I : Finset (List α)}
    (hI : Covers T t (40 * t) I) {occ : List α → ℕ}
    (hocc : ∀ w ∈ I, occ w + w.length ≤ T.length ∧ sub T (occ w) w.length = w)
    {j k : ℕ} {X : List (α × ℕ)} (h : Run D j X k) (hk2 : 2 ≤ k) (h1 : 40 * t ≤ k * X.length)
    (h2 : 8 * ((3:ℝ) / 2) ^ j ≤ t) :
    ∃ a ∈ I, ∃ i, i ≤ 80 * t ∧
      (∀ z : ℤ, (occ a + i : ℕ) + 2 * t ≤ z → z ≤ (occ a + i : ℕ) + 14 * t → ¬ Cut D (2 * j + 1) z) ∧
      (∀ z : ℤ, (occ a + i : ℕ) + 2 * t ≤ z → z ≤ (occ a + i : ℕ) + 13 * t → Cut D (2 * j) z →
        Blk (H D (2 * j)) (2 * j) z X.length ∧ lab D (H D (2 * j)) z X.length = X) ∧
      ∃ z : ℤ, (occ a + i : ℕ) + 4 * t ≤ z ∧ z ≤ (occ a + i : ℕ) + 5 * t ∧ Cut D (2 * j) z := by
  obtain ⟨x, l, hb, hw, rfl⟩ := h
  have hs : (1:ℝ) ≤ ((3:ℝ) / 2) ^ j := one_le_pow₀ (by norm_num)
  have ht8 : (8:ℝ) ≤ t := by linarith
  have ht8' : 8 ≤ t := by exact_mod_cast ht8
  have hTn := hT.1
  have h5 : (lb D (2 * j) x 0).length = len D (2 * j) x := by simp [lb, lab, pt]
  rw [h5] at h1 ⊢
  have hlk := (run_word (by omega) hb hw).1
  have hpt := run_pt (by omega) hb hw
  have hx := hw.2.2.2.1
  have hx0 := hw.1
  have hxn := hw.2.1
  have hp0 := (len_spec hx).1
  have hu : ((D.u j : ℕ) : ℝ) ≤ ((3:ℝ) / 2) ^ j := by rw [hD j]; exact Nat.floor_le (by positivity)
  have hp : 8 * len D (2 * j) x ≤ t := by
    have h7 := (act_all hb hw hk2 0 (by omega)).2.1
    rw [show 2 * j / 2 = j by omega] at h7
    have h7 : len D (2 * j) x ≤ D.u j := h7
    have h8 : ((8 * len D (2 * j) x : ℕ) : ℝ) ≤ t := by
      push_cast
      have : ((len D (2 * j) x : ℕ) : ℝ) ≤ D.u j := by exact_mod_cast h7
      linarith
    exact_mod_cast h8
  have hr : r D (2 * j + 1) ≤ 2 * t := by
    have h7 := r_le hD (2 * j + 1)
    rw [show (2 * j + 1) / 2 = j by omega] at h7
    have h8 : ((r D (2 * j + 1) : ℕ) : ℝ) ≤ ((2 * t : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h8
  have hTn := hT.1
  have ht0 : 0 < t := by
    have : (0:ℝ) < t := by linarith
    exact_mod_cast this
  -- a part of length `16 t` of the run
  have part : ∃ o : ℕ, o + 16 * t ≤ 40 * t ∧ ∃ a ∈ I, ∃ i, i + 16 * t ≤ a.length ∧
      sub T (occ a + i) (16 * t) = wd D (x + o) (16 * t) := by
    have e0 : wd D x (40 * t) = sub T x.toNat (40 * t) := by
      rw [hT.sub (by omega)]; unfold wd
      exact List.map_congr_left fun i _ => by rw [show ((x.toNat : ℕ) : ℤ) = x by omega]
    obtain ⟨y₁, y₂, e, p1, p2⟩ := hI.2 (wd D x (40 * t)) (by rw [e0]; exact sub_infix _ _ _) (by simp)
    have eL : 40 * t = y₁.length + y₂.length := by simpa using congrArg List.length e
    have key : ∀ (o : ℕ) (y : List α), 20 * t ≤ y.length → o + y.length ≤ 40 * t → Pc I t y →
        wd D (x + o) y.length = y → ∃ o : ℕ, o + 16 * t ≤ 40 * t ∧ ∃ a ∈ I, ∃ i, i + 16 * t ≤ a.length ∧
          sub T (occ a + i) (16 * t) = wd D (x + o) (16 * t) := by
      intro o y y1 y2 hy ey
      obtain ⟨u, z, v, e', l1, l2, hz⟩ := hy
      have eL' : y.length = u.length + z.length + v.length := by
        have := congrArg List.length e'; simpa [add_assoc] using this
      obtain ⟨a, ha, hza⟩ := hz.resolve_left (by rintro rfl; simp at eL'; omega)
      obtain ⟨o1, o2⟩ := hocc a ha
      obtain ⟨i, i1, i2⟩ := infix_pos hza
      refine ⟨o + u.length, by omega, a, ha, i, by omega, ?_⟩
      have t1 : wd D (x + o + u.length) z.length = z := by
        rw [eL', wd_add, wd_add, e'] at ey
        exact List.append_inj_right (List.append_inj_left ey (by simp)) (by simp)
      have t2 : sub T (occ a + i) z.length = z := by rw [← sub_sub T (k := a.length) i1, o2, i2]
      have t3 : sub T (occ a + i) (16 * t) = z.take (16 * t) := by
        rw [← t2]; unfold sub; rw [List.take_take, min_eq_left (by omega)]
      rw [t3, ← t1]
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 16 * t ≤ z.length by omega)
      rw [hr, wd_add, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      congr 1; push_cast; ring
    have e1 := e
    rw [eL, wd_add] at e1
    by_cases hc : 20 * t ≤ y₁.length
    · exact key 0 y₁ hc (by omega) p1 (by rw [Nat.cast_zero, add_zero]; exact List.append_inj_left e1 (by simp))
    · exact key y₁.length y₂ (by omega) (by omega) p2 (List.append_inj_right e1 (by simp))
  obtain ⟨o, o1, a, ha, i, i1, i3⟩ := part
  obtain ⟨oc1, oc2⟩ := hocc a ha
  have i2 := (hI.1 a ha).2
  rw [hT.sub (by omega)] at i3
  set x' : ℤ := x + o with hx'
  set d : ℤ := (occ a + i : ℕ) - x' with hd
  have htt : ∀ z, x' ≤ z → z < x' + (16 * t : ℕ) → D.t z = D.t (z + d) := by
    intro z z1 z2
    have := congrArg (fun w => w[(z - x').toNat]?) i3
    have hz : (z - x').toNat < 16 * t := by omega
    simp only [wd, List.getElem?_map, List.getElem?_range hz, Option.map_some, Option.some.injEq] at this
    rw [show x' + ((z - x').toNat : ℤ) = z by omega,
      show ((occ a + i : ℕ) : ℤ) + ((z - x').toNat : ℤ) = z + d by omega] at this
    exact this.symm
  have g := local_ (D := D) (a := x') (b := x' + (16 * t : ℕ)) (d := d) (by omega) (by omega) (by omega)
    (by omega) htt (2 * j + 1)
  have g' := g.low
  refine ⟨a, ha, i, by omega, ?_, ?_, ?_⟩
  · intro z z1 z2 hc
    have e := g.2 (z - d) (by omega) (by omega)
    rw [show z - d + d = z by ring] at e
    exact not_inner hb ⟨z - d, by omega, by omega, e.trans hc⟩
  · intro z z1 z2 hc
    have e := g'.2 (z - d) (by omega) (by omega)
    rw [show z - d + d = z by ring] at e
    have hc' : Cut D (2 * j) (z - d) := e.trans hc
    obtain ⟨i', hi'⟩ := pt_of_cut hx (by omega) hc'
    have hlt : pt D (2 * j) x i' < x + l := by rw [← hi']; omega
    have hL := run_labels (by omega) hb i' hlt
    have hlen : len D (2 * j) (pt D (2 * j) x i') = len D (2 * j) x := by
      simpa [lb, lab, pt] using congrArg List.length hL
    have hB := pt_blk hx i'
    rw [← hi'] at hB hlen
    rw [hlen] at hB
    have h9 := g'.blk (by omega) (by omega) hB
    have h10 := g'.lab (x := z - d) (l := len D (2 * j) x) (by omega) (by omega)
    rw [show z - d + d = z by ring] at h9 h10
    refine ⟨h9, ?_⟩
    rw [← h10, ← hL]
    unfold lb
    rw [← hi', hlen]
  · set p := len D (2 * j) x with hpd
    have e1 := Nat.div_add_mod (o + 4 * t) p
    have e2 := Nat.mod_lt (o + 4 * t) hp0
    set c := (o + 4 * t) / p
    have e3 : (c + 1) * p = p * c + p := by ring
    have hck : c + 1 ≤ k := by
      by_contra hcon
      have : k * p ≤ c * p := Nat.mul_le_mul_right p (by omega)
      have : c * p = p * c := mul_comm _ _
      omega
    have h7 := hpt (c + 1) hck
    have h8 := pt_cut hx (c + 1)
    rw [h7, e3] at h8
    refine ⟨x + (p * c + p : ℕ) + d, by omega, by omega, ?_⟩
    exact (g'.2 (x + (p * c + p : ℕ)) (by omega) (by omega)).symm.trans h8

/-- Lemma 4.3 -/
theorem exponents2 (hD : Scaled D) (hT : Text D T) (I : ℕ → Finset (List α))
    (hI : ∀ i, Covers T (2 ^ i) (40 * 2 ^ i) (I i))
    (P : Finset (ℕ × List (α × ℕ))) (hP : ∀ x ∈ P, 2 ^ 14 ≤ mex D x.1 x.2) :
    ∑ x ∈ P, Nat.log 2 (mex D x.1 x.2) ≤ 1134 * ∑ i ∈ range (Nat.log 2 T.length + 1), (I i).card := by
  have hocc : ∀ w : List α, ∃ b, w <:+: T → b + w.length ≤ T.length ∧ sub T b w.length = w := by
    intro w
    by_cases h : w <:+: T
    · obtain ⟨b, h1, h2⟩ := infix_pos h; exact ⟨b, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose occ hocc using hocc
  let N := Nat.log 2 T.length + 1
  let c : ℕ × List (α × ℕ) → ℕ → Prop := fun x i =>
    8 * ((3:ℝ) / 2) ^ x.1 ≤ ((2 ^ i : ℕ) : ℝ) ∧ 40 * 2 ^ i ≤ mex D x.1 x.2 * x.2.length
  -- many scales for one pair
  have many : ∀ x ∈ P, Nat.log 2 (mex D x.1 x.2) ≤ 14 * ((range N).filter (c x)).card := by
    intro x hx
    have he := hP x hx
    have hr := mex_run (D := D) (j := x.1) (X := x.2) (by omega)
    obtain ⟨p1, p2⟩ := hr.le
    have hsc := hr.scale hD (by omega)
    set e := mex D x.1 x.2
    set p := x.2.length
    have L1 : 14 ≤ Nat.log 2 e := Nat.le_log_of_pow_le (by norm_num) he
    have L2 : 2 ^ Nat.log 2 e ≤ e := Nat.pow_log_le_self 2 (by omega)
    have L3 : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
    have L4 : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    set L := Nat.log 2 e
    set lp := Nat.log 2 p
    have sub : Icc (lp + 8) (lp + L - 6) ⊆ (range N).filter (c x) := by
      intro i hi
      obtain ⟨i1, i2⟩ := mem_Icc.1 hi
      have hup : 40 * 2 ^ i ≤ e * p := by
        calc 40 * 2 ^ i ≤ 64 * 2 ^ (lp + L - 6) := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by norm_num) i2)
          _ = 2 ^ L * 2 ^ lp := by
            rw [← pow_add, show (64:ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
          _ ≤ e * p := Nat.mul_le_mul L2 L3
      refine mem_filter.2 ⟨mem_range.2 ?_, ?_, hup⟩
      · have : 2 ^ i ≤ T.length := by have := hT.1; omega
        have := Nat.le_log_of_pow_le (by norm_num) this
        omega
      · have h4 : 128 * p ≤ 2 ^ i := by
          calc 128 * p ≤ 2 ^ 7 * 2 ^ (lp + 1) := by omega
            _ = 2 ^ (lp + 8) := by rw [← pow_add]; congr 1; omega
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) i1
        have h5 : (128:ℝ) * p ≤ ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast h4
        have : (0:ℝ) ≤ p := by positivity
        linarith
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    omega
  -- few pairs at one scale
  have few : ∀ i, (P.filter fun x => c x i).card ≤ 81 * (I i).card := by
    intro i
    have ht : 0 < 2 ^ i := by positivity
    have key : ∀ x : ℕ × List (α × ℕ), ∃ y : List α × ℕ, x ∈ P.filter (fun x => c x i) →
        y.1 ∈ I i ∧ y.2 ≤ 80 * 2 ^ i ∧
        (∀ z : ℤ, (occ y.1 + y.2 : ℕ) + 2 * (2 ^ i : ℕ) ≤ z → z ≤ (occ y.1 + y.2 : ℕ) + 14 * (2 ^ i : ℕ) →
          ¬ Cut D (2 * x.1 + 1) z) ∧
        (∀ z : ℤ, (occ y.1 + y.2 : ℕ) + 2 * (2 ^ i : ℕ) ≤ z → z ≤ (occ y.1 + y.2 : ℕ) + 13 * (2 ^ i : ℕ) →
          Cut D (2 * x.1) z → Blk (H D (2 * x.1)) (2 * x.1) z x.2.length ∧
            lab D (H D (2 * x.1)) z x.2.length = x.2) ∧
        ∃ z : ℤ, (occ y.1 + y.2 : ℕ) + 4 * (2 ^ i : ℕ) ≤ z ∧ z ≤ (occ y.1 + y.2 : ℕ) + 5 * (2 ^ i : ℕ) ∧
          Cut D (2 * x.1) z := by
      intro x
      by_cases hx : x ∈ P.filter fun x => c x i
      · obtain ⟨hx1, c1, c2⟩ := mem_filter.1 hx
        have he := hP x hx1
        obtain ⟨a, ha, i0, r⟩ := (mex_run (D := D) (j := x.1) (X := x.2) (by omega)).seen2 hD hT
          (hI i) (occ := occ) (fun w hw => hocc w ((hI i).1 w hw).1) (by omega) c2 c1
        exact ⟨(a, i0), fun _ => ⟨ha, r⟩⟩
      · exact ⟨([], 0), fun h => absurd h hx⟩
    choose y hy using key
    have : (P.filter fun x => c x i).card ≤ (I i ×ˢ range 81).card := by
      refine card_le_card_of_injOn (fun x => ((y x).1, (y x).2 / 2 ^ i)) (fun x hx => ?_) ?_
      · obtain ⟨a1, a2, -⟩ := hy x (mem_coe.1 hx)
        exact mem_coe.2 (mem_product.2 ⟨a1, mem_range.2 (by
          rw [Nat.div_lt_iff_lt_mul ht]; omega)⟩)
      · intro x hx x' hx' e
        obtain ⟨-, -, a3, a4, z, a5, a6, a7⟩ := hy x (mem_coe.1 hx)
        obtain ⟨-, -, b3, b4, z', b5, b6, b7⟩ := hy x' (mem_coe.1 hx')
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        have d1 := Nat.div_add_mod (y x).2 (2 ^ i)
        have d2 := Nat.div_add_mod (y x').2 (2 ^ i)
        have d3 := Nat.mod_lt (y x).2 ht
        have d4 := Nat.mod_lt (y x').2 ht
        rw [e2] at d1
        rw [e1] at a3 a4 a5 a6
        rcases lt_trichotomy x.1 x'.1 with hj | hj | hj
        · exact absurd (Cut.down b7 (by omega)) (a3 z' (by omega) (by omega))
        · have r1 := a4 z' (by omega) (by omega) (by rw [hj]; exact b7)
          have r2 := b4 z' (by omega) (by omega) b7
          rw [hj] at r1
          have hl := r1.1.unique r2.1
          refine Prod.ext hj ?_
          rw [← r1.2, ← r2.2, hl]
        · exact absurd (Cut.down a7 (by omega)) (b3 z (by omega) (by omega))
    rw [card_product, card_range] at this
    omega
  have c1 : ∑ x ∈ P, Nat.log 2 (mex D x.1 x.2) ≤ ∑ i ∈ range N, 1134 * (I i).card := by
    calc _ ≤ ∑ x ∈ P, 14 * ((range N).filter (c x)).card := sum_le_sum many
      _ = ∑ i ∈ range N, 14 * (P.filter fun x => c x i).card := by
        simp only [card_filter, mul_sum]
        rw [sum_comm]
      _ ≤ _ := sum_le_sum fun i _ => by have := few i; omega
  rwa [← mul_sum] at c1

end Grammar.Parts
