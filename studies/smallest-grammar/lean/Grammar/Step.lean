import Grammar.Trans

/-! # One transition as an extension of the grammar -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

theorem Made.trans_avail {S S' : Set (List α)} {k : ℕ} {w : List α} (h : Made S k w) (hS : S ⊆ S') :
    ∃ parts : List (List α), parts ≠ [] ∧ (∀ p ∈ parts, p ∈ S') ∧ parts.flatten = w ∧
      parts.length ≤ k := h.mono hS le_rfl

/-- the listed strings are few and cheap -/
theorem listed_avail (hD : Scaled D) {q m R : ℕ} {I : Finset ℕ} {B : ℝ} (hB : 9 / 4 ≤ B)
    (hm : (m:ℝ) ≤ 2 * B ^ 2 * ((3:ℝ) / 2) ^ (q / 2)) (hR : 52 * B ^ 2 ≤ R)
    {c : ℕ} {S : Set (List α)} (h : Avail c S) (hS : BW D q ⊆ S) :
    Avail (c + I.card * R ^ 3) (S ∪ Listed D q I (2 * m)) := by
  have hs : (0:ℝ) < ((3:ℝ) / 2) ^ (q / 2) := by positivity
  have hB2 : 5 ≤ B ^ 2 := by nlinarith
  have hmr : ((2 * m : ℕ) : ℝ) / ((3:ℝ) / 2) ^ (q / 2) ≤ 4 * B ^ 2 := by
    rw [div_le_iff₀ hs]; push_cast; linarith
  have hc : ∀ a : ℕ, (ccuts D q a (a + (2 * m : ℕ))).card ≤ R := by
    intro a
    have h1 := ccuts_card hD q (a := a) (b := a + (2 * m : ℕ)) (by omega)
    rw [show ((a + (2 * m : ℕ) - a : ℤ) : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring] at h1
    have : ((ccuts D q a (a + (2 * m : ℕ))).card : ℝ) ≤ R := by linarith
    exact_mod_cast this
  let F : Finset (List α) := (I.biUnion fun a =>
    (ccuts D q a (a + (2 * m : ℕ)) ×ˢ ccuts D q a (a + (2 * m : ℕ))).image
      fun z => wd D z.1 (z.2 - z.1).toNat).filter fun w => w ∈ Listed D q I (2 * m)
  have hF : F.card ≤ I.card * R ^ 2 := by
    refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun a _ => card_image_le.trans ?_
    rw [card_product, pow_two]
    exact Nat.mul_le_mul (hc a) (hc a)
  have h1 := h.family F (fun _ => R) (by
    intro w hw
    obtain ⟨a, ha, y, y', y1, y2, y3, y4, y5, y6, rfl⟩ := (mem_filter.1 hw).2
    refine (row_len hD y1 y2 y3 (by omega) y6 ?_).trans_avail hS
    have : ((y' - y : ℤ) : ℝ) / ((3:ℝ) / 2) ^ (q / 2) ≤ 4 * B ^ 2 := by
      refine le_trans (div_le_div_of_nonneg_right ?_ hs.le) hmr
      exact_mod_cast (by omega : y' - y ≤ ((2 * m : ℕ) : ℤ))
    linarith)
  refine h1.mono ?_ ?_
  · rw [sum_const, smul_eq_mul, pow_succ, ← mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hF) _
  · rintro w (hw | hw)
    · exact Or.inl hw
    · right
      have hw' := hw
      obtain ⟨a, ha, y, y', y1, y2, y3, y4, y5, y6, rfl⟩ := hw'
      refine mem_coe.2 (mem_filter.2 ⟨mem_biUnion.2 ⟨a, ha, mem_image.2 ⟨(y, y'), mem_product.2 ⟨?_, ?_⟩, rfl⟩⟩, hw⟩)
      · exact mem_filter.2 ⟨mem_Icc.2 (by omega), y1⟩
      · exact mem_filter.2 ⟨mem_Icc.2 (by omega), y2⟩

/-- the pairs with large exponents -/
noncomputable def Pairs (D : Data α) (hD : Scaled D) (J : ℕ) : Finset (ℕ × List (α × ℕ)) :=
  ((range J).biUnion fun j => (windows_len hD (2 * j) 1).1.toFinset.image fun X => (j, X)).filter
    fun x => 2 ^ 14 ≤ mex D x.1 x.2

/-- the tables -/
theorem tables_avail (hD : Scaled D) {b v K R : ℕ} {B : ℝ} (hb : 0 < b) (hB : B = ((3:ℝ) / 2) ^ b)
    (hB2 : 9 / 4 ≤ B) (hK : 2 ≤ K) (hR : 18 * B ≤ R) (P : Finset (ℕ × List (α × ℕ)))
    (hP : ∀ x ∈ P, x.1 / b = v ∧ 2 ^ 14 ≤ mex D x.1 x.2)
    {c : ℕ} {S : Set (List α)} (h : Avail c S) (hS : BW D (2 * (b * v)) ⊆ S) :
    Avail (c + ∑ x ∈ P, (R + K * K * (Nat.log K (mex D x.1 x.2) + 1)))
      (S ∪ ⋃ x ∈ P, Tab (x.2.map Prod.fst) K (Nat.log K (mex D x.1 x.2) + 1)) := by
  refine h.bind P _ _ fun x hx c' S' hS' h' => ?_
  obtain ⟨hv, he⟩ := hP x hx
  obtain ⟨y, l, hbl, hw, hX⟩ := mex_run (D := D) (j := x.1) (X := x.2) (by omega)
  have hy := hw.2.2.2.1
  have hv1 : b * v ≤ x.1 := by rw [← hv]; exact Nat.mul_div_le _ _
  have hv2 : x.1 < b * v + b := by rw [← hv]; exact Nat.lt_mul_div_succ _ hb
  have hsv : ((3:ℝ) / 2) ^ (2 * (b * v) / 2) = B ^ v := by
    rw [show 2 * (b * v) / 2 = b * v by omega, pow_mul, hB]
  have hu : ((D.u x.1 : ℕ) : ℝ) ≤ ((3:ℝ) / 2) ^ x.1 := by rw [hD]; exact Nat.floor_le (by positivity)
  have hsj : ((3:ℝ) / 2) ^ x.1 ≤ B * B ^ v := by
    have : B * B ^ v = ((3:ℝ) / 2) ^ (b * v + b) := by rw [hB, pow_add, pow_mul]; ring
    rw [this]; exact pow_le_pow_right₀ (by norm_num) hv2.le
  have hB0 := pt_blk hy 0
  have hact := act_all hbl hw (by omega) 0 (by omega)
  have ho := pt_mono hy
  have hend := hw.end_
  have h1 : pt D (2 * x.1) y 1 ≤ y + l := by rw [← hend]; exact ho.monotone (by omega)
  simp only [pt] at hB0 hact h1
  have hact2 := hact.2.1
  rw [show 2 * x.1 / 2 = x.1 by omega] at hact2
  have hXw : x.2.map Prod.fst = wd D y (len D (2 * x.1) y) := by rw [← hX]; exact wd_lab _ _ _
  have hle : 2 * (b * v) ≤ 2 * x.1 := by omega
  have hmade : Made (BW D (2 * (b * v))) R (x.2.map Prod.fst) := by
    rw [hXw]
    have h2 := row_len hD (q := 2 * (b * v)) (a := y) (b := y + len D (2 * x.1) y) (N := R)
      (Cut.down hy hle) (Cut.down hB0.2.2.1 hle) (by have := hB0.1; omega) hw.1
      (by have := hw.2.1; omega) (by
        rw [hsv, show ((y + len D (2 * x.1) y - y : ℤ) : ℝ) = len D (2 * x.1) y by push_cast; ring]
        have h3 : ((len D (2 * x.1) y : ℕ) : ℝ) ≤ D.u x.1 := by exact_mod_cast hact2
        have : ((len D (2 * x.1) y : ℕ) : ℝ) / B ^ v ≤ B := by
          rw [div_le_iff₀ (by rw [hB]; positivity)]; linarith
        linarith)
    rwa [show (y + (len D (2 * x.1) y : ℤ) - y).toNat = len D (2 * x.1) y by omega] at h2
  obtain ⟨parts, p1, p2, p3, p4⟩ := hmade
  have h2 := h'.add parts p1 fun p hp => hS' (hS (p2 p hp))
  rw [p3] at h2
  refine (table (K := K) h2 (Set.mem_insert _ _) (by omega) (Nat.log K (mex D x.1 x.2) + 1)).mono
    (by rw [add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_right p4 _) _) ?_
  rintro w (hw | hw)
  · exact Or.inl (Or.inr hw)
  · exact Or.inr hw

/-- the cost of a coarse word -/
noncomputable def kap (D : Data α) (b : ℕ) (B : ℝ) (K V : ℕ) (I : ℕ → Finset ℕ) (m : ℕ → ℕ)
    (a : ℕ × List α) : ℕ :=
  if Cheap D b a.1 (I a.1) (m a.1) a.2 then 2 ^ 32
  else if h : ∃ y : ℕ × ℕ × List (α × ℕ), GrpW D b a.1 B y.1 y.2.1 y.2.2 a.2 then
    ⌈25 * (h.choose.2.1 : ℝ) * B⌉₊
  else if h : ∃ y : ℤ × ℕ, ∃ j k X, RunW D b a.1 B K V y.1 y.2 j k X a.2 then
    7 * ((range (V + 1)).filter fun v' => a.1 + 1 ≤ v' ∧ B ^ v' ≤ (h.choose.2 : ℝ)).card
  else 0

/-- one transition -/
theorem step (hD : Scaled D) {T : List α} (hT : Text D T) {b v V K R R' : ℕ} {B : ℝ}
    {I : ℕ → Finset ℕ} {m : ℕ → ℕ} (hb : 2 ≤ b) (hB : B = ((3:ℝ) / 2) ^ b) (hK : B ≤ K)
    (hI : ∀ p k, k ≤ m v → p + k ≤ T.length →
      ∃ a ∈ I v, ∃ i, i + k ≤ 2 * m v ∧ a + i + k ≤ T.length ∧ sub T (a + i) k = sub T p k)
    (hm : B ^ 2 * B ^ v ≤ m v) (hm' : (m v : ℝ) ≤ 2 * B ^ 2 * B ^ v)
    (hR : 52 * B ^ 2 ≤ R) (hR' : 18 * B ≤ R') (hV : ∀ v', B ^ v' ≤ D.n → v' ≤ V) (hv : v < V)
    {c : ℕ} (h : Avail c (BW D (2 * (b * v)))) :
    Avail (c + (I v).card * R ^ 3 +
      ∑ x ∈ (Pairs D hD (b * V)).filter (fun x => x.1 / b = v),
        (R' + K * K * (Nat.log K (mex D x.1 x.2) + 1)) +
      ∑ w ∈ (bw_finite hD (2 * (b * (v + 1)))).toFinset, kap D b B K V I m (v, w))
      (BW D (2 * (b * (v + 1)))) := by
  have hB94 : 9 / 4 ≤ B := by
    rw [hB]
    calc (9/4:ℝ) = (3/2) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb
  have hK2 : 2 ≤ K := by
    have : (2:ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hsv : ((3:ℝ) / 2) ^ (2 * (b * v) / 2) = B ^ v := by
    rw [show 2 * (b * v) / 2 = b * v by omega, pow_mul, hB]
  have h1 := listed_avail hD (q := 2 * (b * v)) (m := m v) (R := R) (I := I v) hB94
    (by rw [hsv]; exact hm') hR h subset_rfl
  have h2 := tables_avail hD (b := b) (v := v) (K := K) (R := R') (by omega) hB hB94 hK2 hR'
    ((Pairs D hD (b * V)).filter fun x => x.1 / b = v)
    (fun x hx => ⟨(mem_filter.1 hx).2, (mem_filter.1 (mem_filter.1 hx).1).2⟩) h1 Set.subset_union_left
  refine (h2.family (bw_finite hD (2 * (b * (v + 1)))).toFinset (fun w => kap D b B K V I m (v, w)) ?_).mono
    le_rfl (fun w hw => Or.inr (mem_coe.2 ((Set.Finite.mem_toFinset _).2 hw)))
  intro w hw
  have hw := (Set.Finite.mem_toFinset _).1 hw
  unfold kap
  split_ifs with c1 c2 c3
  · exact c1.trans_avail Set.subset_union_left
  · exact c2.choose_spec.2.2.2.2.2.2.trans_avail
      (Set.subset_union_left.trans Set.subset_union_left)
  · obtain ⟨j, k, X, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := c3.choose_spec
    have r5 : wd D _ _ = w := r5
    have r6 : j / b = v := r6
    have r9 : w = _ := r9
    have hk := r7.le_mex
    have h3 := digits (w := X.map Prod.fst) hK2 (Nat.log K k) k (by omega)
      (Nat.lt_pow_succ_log_self (by omega) k)
    rw [← r9] at h3
    refine (h3.mono ?_ r10).trans_avail subset_rfl
    rintro u ⟨a, i, a1, a2, a3, a4⟩
    refine Or.inr (Set.mem_iUnion₂.2 ⟨(j, X), ?_, a, i, a1, a2, ?_, a4⟩)
    · have hj : j < b * V := by
        have e1 := Nat.lt_mul_div_succ j (show 0 < b by omega)
        rw [r6] at e1
        exact e1.trans_le (Nat.mul_le_mul_left _ hv)
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_biUnion.2 ⟨j, mem_range.2 hj, mem_image.2 ⟨X, ?_, rfl⟩⟩,
        r8.trans hk⟩, r6⟩
      obtain ⟨y, l, -, hy, hX⟩ := r7
      rw [Set.Finite.mem_toFinset, ← hX]
      exact lb_mem hy (by omega)
    · have := Nat.log_mono_right (b := K) hk
      show i < Nat.log K (mex D j X) + 1
      omega
  · exfalso
    rcases coarse hD hT hb hB hK hI hm hV hw with h3 | ⟨j, k, L, h3⟩ | ⟨x, l, j, k, X, h3⟩
    · exact c1 h3
    · exact c2 ⟨(j, k, L), h3⟩
    · exact c3 ⟨(x, l), j, k, X, h3⟩

end Grammar.Parts
