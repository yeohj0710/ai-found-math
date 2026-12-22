import Grammar.Merge

/-! # Lemma 4.3: large exponents are rare -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

/-- `[x, x+l)` is a block of `I_j` that consists of `k` blocks of `P_j` with label `X` -/
def Run (D : Data α) (j : ℕ) (X : List (α × ℕ)) (k : ℕ) : Prop :=
  ∃ x l, Blk (H D (2 * j + 1)) (2 * j + 1) x l ∧ Win D (2 * j) k x l ∧ lb D (2 * j) x 0 = X

theorem Run.le {j k : ℕ} {X : List (α × ℕ)} (h : Run D j X k) : 0 < X.length ∧ k * X.length ≤ D.n := by
  obtain ⟨x, l, h1, h2, rfl⟩ := h
  have h3 := (run_word (by omega) h1 h2).1
  have h4 := (len_spec h2.2.2.2.1).1
  have h5 : (lb D (2 * j) x 0).length = len D (2 * j) x := by simp [lb, lab, pt]
  have := h2.1; have := h2.2.1
  rw [h5]
  exact ⟨h4, by omega⟩

/-- the scale is comparable with the length of the base -/
theorem Run.scale (hD : Scaled D) {j k : ℕ} {X : List (α × ℕ)} (h : Run D j X k) (hk : 169 ≤ k) :
    ((3:ℝ) / 2) ^ j ≤ 13 * X.length := by
  obtain ⟨x, l, h1, h2, rfl⟩ := h
  have h3 := (run_word (by omega) h1 h2).1
  have h5 : (lb D (2 * j) x 0).length = len D (2 * j) x := by simp [lb, lab, pt]
  have h6 := win_card hD h2
  rw [show 2 * j / 2 = j by omega] at h6
  rw [h5]
  have hs : (0:ℝ) < ((3:ℝ) / 2) ^ j := by positivity
  have hk' : (169:ℝ) ≤ k := by exact_mod_cast hk
  have h7 : (l:ℝ) = k * len D (2 * j) x := by exact_mod_cast h3
  rw [h7, ← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ hs] at h6
  have h8 : 12 / 13 * (k:ℝ) * ((3:ℝ) / 2) ^ j ≤ (k - 13) * ((3:ℝ) / 2) ^ j := by
    apply mul_le_mul_of_nonneg_right _ hs.le; linarith
  have h9 : (k:ℝ) * ((3:ℝ) / 2) ^ j ≤ k * (13 * len D (2 * j) x) := by nlinarith
  exact le_of_mul_le_mul_left h9 (by linarith)

/-- a long run is seen in a listed interval -/
theorem Run.seen (hD : Scaled D) {T : List α} (hT : Text D T) {t : ℕ} {I : Finset ℕ}
    (hI : ∀ p k, k ≤ 16 * t → p + k ≤ T.length →
      ∃ a ∈ I, ∃ i, i + k ≤ 2 * (16 * t) ∧ a + i + k ≤ T.length ∧ sub T (a + i) k = sub T p k)
    {j k : ℕ} {X : List (α × ℕ)} (h : Run D j X k) (hk2 : 2 ≤ k) (h1 : 16 * t ≤ k * X.length)
    (h2 : 8 * ((3:ℝ) / 2) ^ j ≤ t) :
    ∃ a ∈ I, ∃ i, i ≤ 16 * t ∧
      (∀ z : ℤ, (a + i : ℕ) + 2 * t ≤ z → z ≤ (a + i : ℕ) + 14 * t → ¬ Cut D (2 * j + 1) z) ∧
      (∀ z : ℤ, (a + i : ℕ) + 2 * t ≤ z → z ≤ (a + i : ℕ) + 13 * t → Cut D (2 * j) z →
        Blk (H D (2 * j)) (2 * j) z X.length ∧ lab D (H D (2 * j)) z X.length = X) ∧
      ∃ z : ℤ, (a + i : ℕ) + 4 * t ≤ z ∧ z ≤ (a + i : ℕ) + 5 * t ∧ Cut D (2 * j) z := by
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
  obtain ⟨a, ha, i, i1, i2, i3⟩ := hI x.toNat (16 * t) le_rfl (by omega)
  rw [hT.sub (by omega), hT.sub (by omega)] at i3
  set d : ℤ := (a + i : ℕ) - x with hd
  have htt : ∀ z, x ≤ z → z < x + (16 * t : ℕ) → D.t z = D.t (z + d) := by
    intro z z1 z2
    have := congrArg (fun w => w[(z - x).toNat]?) i3
    have hz : (z - x).toNat < 16 * t := by omega
    simp only [List.getElem?_map, List.getElem?_range hz, Option.map_some, Option.some.injEq] at this
    rw [show ((x.toNat : ℤ)) + ((z - x).toNat : ℤ) = z by omega,
      show ((a + i : ℕ) : ℤ) + ((z - x).toNat : ℤ) = z + d by omega] at this
    exact this.symm
  have g := local_ (D := D) (a := x) (b := x + (16 * t : ℕ)) (d := d) hx0 (by omega) (by omega)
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
    have e1 := Nat.div_add_mod (4 * t) p
    have e2 := Nat.mod_lt (4 * t) hp0
    set c := 4 * t / p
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

/-- the largest exponent -/
noncomputable def mex (D : Data α) (j : ℕ) (X : List (α × ℕ)) : ℕ :=
  ((range (D.n + 1)).filter fun k => Run D j X k).sup id

theorem Run.le_mex {j k : ℕ} {X : List (α × ℕ)} (h : Run D j X k) : k ≤ mex D j X := by
  obtain ⟨h1, h2⟩ := h.le
  have : k ≤ D.n := (Nat.le_mul_of_pos_right k h1).trans h2
  exact le_sup (f := id) (mem_filter.2 ⟨mem_range.2 (by omega), h⟩)

theorem mex_run {j : ℕ} {X : List (α × ℕ)} (h : 0 < mex D j X) : Run D j X (mex D j X) := by
  have hne : ((range (D.n + 1)).filter fun k => Run D j X k).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    unfold mex at h
    rw [hcon] at h
    simp at h
  obtain ⟨k, h1, h2⟩ := exists_mem_eq_sup _ hne id
  unfold mex
  rw [h2]
  exact (mem_filter.1 h1).2

end Grammar.Parts

namespace Grammar

variable {α : Type} {T : List α}

/-- sums of covers over geometric scales -/
theorem cover_sum (h0 : T ≠ []) {β : ℝ} (hβ : 3 / 2 ≤ β) (N : ℕ) (f : ℕ → ℝ)
    (h1 : ∀ i, i < N → f i ≤ 6 * delta T) (h2 : ∀ i, i < N → f i ≤ 1 + T.length / β ^ i)
    (h3 : ∀ i, i < N → β ^ i ≤ T.length) :
    ∑ i ∈ range N, f i ≤ 24 * (delta T * ell T.length (delta T)) := by
  have hd := one_delta h0
  have hdn := delta_length T
  have hb : 0 < β := by linarith
  have c3 : ∀ i ∈ range N, f i ≤ 6 * min (delta T) (T.length / β ^ i) := by
    intro i hi
    have hi := mem_range.1 hi
    have l2 : (1:ℝ) ≤ T.length / β ^ i := (one_le_div (by positivity)).2 (h3 i hi)
    rcases min_choice (delta T) (T.length / β ^ i) with h | h <;> rw [h]
    · exact h1 i hi
    · linarith [h2 i hi]
  have c4 := geo (g := delta T) (β := β) (y := T.length) (by linarith) hβ hdn N
  have c5 := sum_le_sum c3
  rw [← mul_sum] at c5
  have hl0 : 0 ≤ Real.log (T.length / delta T) := Real.log_nonneg ((one_le_div (by linarith)).2 hdn)
  have hl2 : (1:ℝ) / 4 ≤ Real.log β := by
    have h4 : 1 - (3/2:ℝ)⁻¹ ≤ Real.log (3/2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h5 : Real.log (3/2) ≤ Real.log β := Real.log_le_log (by norm_num) hβ
    norm_num at h4 h5 ⊢
    linarith
  have c6 : Real.log (T.length / delta T) / Real.log β ≤ 4 * Real.log (T.length / delta T) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold ell
  have c7 : delta T * (4 + Real.log (T.length / delta T) / Real.log β) ≤
      delta T * (4 + 4 * Real.log (T.length / delta T)) := by gcongr
  nlinarith

open Parts in
theorem exponents {D : Data α} (hD : Scaled D) (hT : Text D T) (h0 : T ≠ [])
    (P : Finset (ℕ × List (α × ℕ))) (hP : ∀ x ∈ P, 2 ^ 14 ≤ mex D x.1 x.2) :
    ((∑ x ∈ P, Nat.log 2 (mex D x.1 x.2) : ℕ) : ℝ) ≤ 2040 * (delta T * ell T.length (delta T)) := by
  have hn : 0 < T.length := List.length_pos_iff.2 h0
  choose I h1 h2 h3 using fun i : ℕ => cover (T := T) h0 (m := 16 * 2 ^ i) (by positivity)
  let N := Nat.log 2 T.length + 1
  let c : ℕ × List (α × ℕ) → ℕ → Prop := fun x i =>
    8 * ((3:ℝ) / 2) ^ x.1 ≤ ((2 ^ i : ℕ) : ℝ) ∧ 16 * 2 ^ i ≤ mex D x.1 x.2 * x.2.length
  -- many scales for one pair
  have many : ∀ x ∈ P, Nat.log 2 (mex D x.1 x.2) ≤ 5 * ((range N).filter (c x)).card := by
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
    have sub : Icc (lp + 8) (lp + L - 4) ⊆ (range N).filter (c x) := by
      intro i hi
      obtain ⟨i1, i2⟩ := mem_Icc.1 hi
      have hup : 16 * 2 ^ i ≤ e * p := by
        calc 16 * 2 ^ i ≤ 16 * 2 ^ (lp + L - 4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) i2)
          _ = 2 ^ L * 2 ^ lp := by
            rw [← pow_add, show (16:ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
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
  have few : ∀ i, (P.filter fun x => c x i).card ≤ 17 * (I i).card := by
    intro i
    have ht : 0 < 2 ^ i := by positivity
    have key : ∀ x : ℕ × List (α × ℕ), ∃ y : ℕ × ℕ, x ∈ P.filter (fun x => c x i) →
        y.1 ∈ I i ∧ y.2 ≤ 16 * 2 ^ i ∧
        (∀ z : ℤ, (y.1 + y.2 : ℕ) + 2 * (2 ^ i : ℕ) ≤ z → z ≤ (y.1 + y.2 : ℕ) + 14 * (2 ^ i : ℕ) →
          ¬ Cut D (2 * x.1 + 1) z) ∧
        (∀ z : ℤ, (y.1 + y.2 : ℕ) + 2 * (2 ^ i : ℕ) ≤ z → z ≤ (y.1 + y.2 : ℕ) + 13 * (2 ^ i : ℕ) →
          Cut D (2 * x.1) z → Blk (H D (2 * x.1)) (2 * x.1) z x.2.length ∧
            lab D (H D (2 * x.1)) z x.2.length = x.2) ∧
        ∃ z : ℤ, (y.1 + y.2 : ℕ) + 4 * (2 ^ i : ℕ) ≤ z ∧ z ≤ (y.1 + y.2 : ℕ) + 5 * (2 ^ i : ℕ) ∧
          Cut D (2 * x.1) z := by
      intro x
      by_cases hx : x ∈ P.filter fun x => c x i
      · obtain ⟨hx1, c1, c2⟩ := mem_filter.1 hx
        have he := hP x hx1
        obtain ⟨a, ha, i0, r⟩ := (mex_run (D := D) (j := x.1) (X := x.2) (by omega)).seen hD hT
          (h3 i) (by omega) c2 c1
        exact ⟨(a, i0), fun _ => ⟨ha, r⟩⟩
      · exact ⟨(0, 0), fun h => absurd h hx⟩
    choose y hy using key
    have : (P.filter fun x => c x i).card ≤ (I i ×ˢ range 17).card := by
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
  have c1 : ∑ x ∈ P, Nat.log 2 (mex D x.1 x.2) ≤ ∑ i ∈ range N, 85 * (I i).card := by
    calc _ ≤ ∑ x ∈ P, 5 * ((range N).filter (c x)).card := sum_le_sum many
      _ = ∑ i ∈ range N, 5 * (P.filter fun x => c x i).card := by
        simp only [card_filter, mul_sum]
        rw [sum_comm]
      _ ≤ _ := sum_le_sum fun i _ => by have := few i; omega
  have c2 := (Nat.cast_le (α := ℝ)).2 c1
  rw [← mul_sum] at c2
  push_cast at c2 ⊢
  have c3 := cover_sum h0 (β := 2) (by norm_num) N (fun i => ((I i).card : ℝ)) (fun i _ => h1 i)
    (fun i _ => ?_) (fun i hi => ?_)
  · linarith
  · refine (h2 i).trans ?_
    push_cast
    gcongr
    have : (0:ℝ) < 2 ^ i := by positivity
    linarith
  · have := Nat.pow_le_of_le_log hn.ne' (show i ≤ Nat.log 2 T.length by omega)
    exact_mod_cast this

end Grammar
