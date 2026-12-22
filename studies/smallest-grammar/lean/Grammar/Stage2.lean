import Grammar.Stage

/-! # The cost of one stage -/

open Classical Finset

namespace Grammar.Parts

theorem mem_pairs {α : Type} {D : Data α} (hD : Scaled D) {J : ℕ} {p : ℕ × List (α × ℕ)} :
    p ∈ Pairs D hD J ↔ p.1 < J ∧ p.2 ∈ Wset D (2 * p.1) 1 ∧ 2 ^ 14 ≤ mex D p.1 p.2 := by
  unfold Pairs
  rw [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨⟨j, h1, h2⟩, h3⟩
    obtain ⟨X, h4, rfl⟩ := mem_image.1 h2
    exact ⟨mem_range.1 h1, (Set.Finite.mem_toFinset _).1 h4, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨p.1, mem_range.2 h1, mem_image.2 ⟨p.2, (Set.Finite.mem_toFinset _).2 h2, rfl⟩⟩, h3⟩

variable {D : Data ℕ}

/-- what the command lists of the program have to satisfy -/
structure Spec (D : Data ℕ) (hD : Scaled D) (b V K : ℕ) (m : ℕ → ℕ) (tb : ℕ → List (List ℕ × ℕ))
    (co : ℕ → List (List ℕ × List (List ℕ))) : Prop where
  t1 : ∀ v < V, ∀ x ∈ tb v, ∃ p ∈ Pairs D hD (b * V), p.1 / b = v ∧ x.1 = p.2.map Prod.fst ∧ 1 ≤ x.2 ∧
    x.2 ≤ Nat.log K (mex D p.1 p.2) + 1
  t2 : ∀ v < V, ∀ p ∈ Pairs D hD (b * V), p.1 / b = v →
    (p.2.map Prod.fst, Nat.log K (mex D p.1 p.2) + 1) ∈ tb v
  c1 : ∀ v < V, ∀ c ∈ co v, ∃ (x : ℤ) (l : ℕ), Blk (H D (2 * (b * (v + 1)))) (2 * (b * (v + 1))) x l ∧ 0 ≤ x ∧
    x + l ≤ D.n ∧ c.1 = wd D x l ∧ (l ≤ m v → (∀ p, p ∈ c.2 ↔ p ∈ Part D (2 * (b * v)) x l) ∧
      c.2.length ≤ (ccuts D (2 * (b * v)) x (x + l)).card ^ 2) ∧ (¬ l ≤ m v → c.2 = [])
  c2 : ∀ v < V, ∀ w ∈ BW D (2 * (b * (v + 1))), ∃ c ∈ co v, c.1 = w

/-- the commands of a stage -/
def stg (K : ℕ) (tb : List (List ℕ × ℕ)) (co : List (List ℕ × List (List ℕ))) : List (List ℕ × List (List ℕ)) :=
  tb.flatMap (tcmds K) ++ co

/-- the word of a block of a long run is a short row -/
theorem run_made (hD : Scaled D) {b v R' : ℕ} {B : ℝ} (hb : 0 < b) (hB : B = ((3:ℝ) / 2) ^ b)
    (hR : 18 * B ≤ R') (hB2 : 9 / 4 ≤ B) {p : ℕ × List (ℕ × ℕ)} (hv : p.1 / b = v) (he : 2 ^ 14 ≤ mex D p.1 p.2) :
    Made (BW D (2 * (b * v))) R' (p.2.map Prod.fst) := by
  obtain ⟨y, l, hbl, hw, hX⟩ := mex_run (D := D) (j := p.1) (X := p.2) (by omega)
  have hy := hw.2.2.2.1
  have hv1 : b * v ≤ p.1 := by rw [← hv]; exact Nat.mul_div_le _ _
  have hv2 : p.1 < b * v + b := by rw [← hv]; exact Nat.lt_mul_div_succ _ hb
  have hsv : ((3:ℝ) / 2) ^ (2 * (b * v) / 2) = B ^ v := by
    rw [show 2 * (b * v) / 2 = b * v by omega, pow_mul, hB]
  have hu : ((D.u p.1 : ℕ) : ℝ) ≤ ((3:ℝ) / 2) ^ p.1 := by rw [hD]; exact Nat.floor_le (by positivity)
  have hsj : ((3:ℝ) / 2) ^ p.1 ≤ B * B ^ v := by
    have : B * B ^ v = ((3:ℝ) / 2) ^ (b * v + b) := by rw [hB, pow_add, pow_mul]; ring
    rw [this]; exact pow_le_pow_right₀ (by norm_num) hv2.le
  have hB0 := pt_blk hy 0
  have hact := act_all hbl hw (by omega) 0 (by omega)
  have ho := pt_mono hy
  have hend := hw.end_
  have h1 : pt D (2 * p.1) y 1 ≤ y + l := by rw [← hend]; exact ho.monotone (by omega)
  simp only [pt] at hB0 hact h1
  have hact2 := hact.2.1
  rw [show 2 * p.1 / 2 = p.1 by omega] at hact2
  have hXw : p.2.map Prod.fst = wd D y (len D (2 * p.1) y) := by rw [← hX]; exact wd_lab _ _ _
  have hle : 2 * (b * v) ≤ 2 * p.1 := by omega
  rw [hXw]
  have h2 := row_len hD (q := 2 * (b * v)) (a := y) (b := y + len D (2 * p.1) y) (N := R')
    (Cut.down hy hle) (Cut.down hB0.2.2.1 hle) (by have := hB0.1; omega) hw.1
    (by have := hw.2.1; omega) (by
      rw [hsv, show ((y + len D (2 * p.1) y - y : ℤ) : ℝ) = len D (2 * p.1) y by push_cast; ring]
      have h3 : ((len D (2 * p.1) y : ℕ) : ℝ) ≤ D.u p.1 := by exact_mod_cast hact2
      have : ((len D (2 * p.1) y : ℕ) : ℝ) / B ^ v ≤ B := by
        rw [div_le_iff₀ (by rw [hB]; positivity)]; linarith
      linarith)
  rwa [show (y + (len D (2 * p.1) y : ℤ) - y).toNat = len D (2 * p.1) y by omega] at h2

variable {hD : Scaled D} {b V K : ℕ} {m : ℕ → ℕ} {tb : ℕ → List (List ℕ × ℕ)}
  {co : ℕ → List (List ℕ × List (List ℕ))}

theorem stage_tab (h : Spec D hD b V K m tb co) {v R' : ℕ} {B : ℝ} (hv : v < V) (hb : 0 < b)
    (hB : B = ((3:ℝ) / 2) ^ b) (hR : 18 * B ≤ R') (hB2 : 9 / 4 ≤ B) (hK : 1 ≤ K) {S : St}
    (hS : BW D (2 * (b * v)) ⊆ Av S) :
    sz (run 1300 ((tb v).flatMap (tcmds K)) S) ≤ sz S + ∑ p ∈ (Pairs D hD (b * V)).filter (fun p => p.1 / b = v),
      (K * (Nat.log K (mex D p.1 p.2) + 1)) * (R' + 2) := by
  have h1 := run_cost (C0 := 1300) (κ := fun _ => R' + 2) (LL := ∅) (R := 0) (N := 0) (by norm_num)
    ((tb v).flatMap (tcmds K)) S (GoodL.flatMap _ fun x hx => by
      obtain ⟨p, p1, p2, p3, -⟩ := h.t1 v hv x hx
      refine tcmds_good (R' := R') hK (fun _ => by omega) (fun _ => by omega) ?_
      rw [p3]
      exact (run_made hD hb hB hR hB2 p2 ((mem_pairs hD).1 p1).2.2).mono hS le_rfl)
  simp only [filter_empty, card_empty, zero_mul, add_zero] at h1
  refine h1.trans (Nat.add_le_add_left ?_ _)
  rw [sum_const, smul_eq_mul, ← sum_mul]
  refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
  let F : Finset (List ℕ) := ((Pairs D hD (b * V)).filter fun p => p.1 / b = v).biUnion fun p =>
    ((range K) ×ˢ (range (Nat.log K (mex D p.1 p.2) + 1))).image fun y => pw (p.2.map Prod.fst) ((y.1 + 1) * K ^ y.2)
  refine (card_le_card (t := F) fun w hw => ?_).trans (card_biUnion_le.trans (sum_le_sum fun p _ =>
    card_image_le.trans (by rw [card_product, card_range, card_range])))
  rw [List.mem_toFinset, List.map_flatMap] at hw
  obtain ⟨x, hx, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := h.t1 v hv x hx
  obtain ⟨a, i, a1, a2, a3, rfl⟩ := (tcmds_words hK x p4 w).1 hw
  refine mem_biUnion.2 ⟨p, mem_filter.2 ⟨p1, p2⟩, mem_image.2 ⟨(a - 1, i), mem_product.2 ⟨mem_range.2 (by omega),
    mem_range.2 (by omega)⟩, ?_⟩⟩
  simp only
  rw [Nat.sub_add_cancel a1, p3]

theorem tab_avail (h : Spec D hD b V K m tb co) {v : ℕ} (hv : v < V) (hK : 1 ≤ K) (S : St)
    {p : ℕ × List (ℕ × ℕ)} (hp : p ∈ Pairs D hD (b * V)) (hpv : p.1 / b = v) :
    Tab (p.2.map Prod.fst) K (Nat.log K (mex D p.1 p.2) + 1) ⊆ Av (run 1300 ((tb v).flatMap (tcmds K)) S) := by
  intro w hw
  have h1 := h.t2 v hv p hp hpv
  obtain ⟨c, c1, c2⟩ := List.mem_map.1 ((tcmds_words hK (p.2.map Prod.fst, Nat.log K (mex D p.1 p.2) + 1) (Nat.le_add_left _ _) w).2 hw)
  rw [← c2]
  exact (run_av 1300 _ S).2 c (List.mem_flatMap.2 ⟨_, h1, c1⟩)

theorem stage_co (h : Spec D hD b V K m tb co) {T : List ℕ} (hT : Text D T) {v R : ℕ} {B : ℝ} (hv : v < V) (hb : 2 ≤ b)
    (hB : B = ((3:ℝ) / 2) ^ b) (hKB : B ≤ K) {s : ℕ} {I : Finset (List ℕ)} (hI : Covers T s (m v) I)
    (hs : (s:ℝ) ≤ 2 * B ^ v) (hm : B ^ 2 * B ^ v ≤ m v) (hm' : (m v : ℝ) ≤ 2 * B ^ 2 * B ^ v)
    (hR : 52 * B ^ 2 ≤ R) (hV : ∀ v', B ^ v' ≤ D.n → v' ≤ V) {S : St} (hS : BW D (2 * (b * v)) ⊆ Av S)
    (hS' : ∀ p ∈ Pairs D hD (b * V), p.1 / b = v →
      Tab (p.2.map Prod.fst) K (Nat.log K (mex D p.1 p.2) + 1) ⊆ Av S) :
    sz (run 1300 (co v) S) ≤ sz S + I.card * R ^ 5 +
      ∑ w ∈ (bw_finite hD (2 * (b * (v + 1)))).toFinset, (1300 + kap D b B K V (fun _ => ∅) m (v, w)) := by
  have hB94 : 9 / 4 ≤ B := by
    rw [hB]
    calc (9/4:ℝ) = (3/2) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb
  have hK2 : 2 ≤ K := by
    have : (2:ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hsv : ((3:ℝ) / 2) ^ (2 * (b * v) / 2) = B ^ v := by
    rw [show 2 * (b * v) / 2 = b * v by omega, pow_mul, hB]
  set q := 2 * (b * v) with hq
  have hσ : (0:ℝ) < ((3:ℝ) / 2) ^ (q / 2) := by positivity
  have hB2 : 5 ≤ B ^ 2 := by nlinarith
  have hmr : ((2 * m v : ℕ) : ℝ) / ((3:ℝ) / 2) ^ (q / 2) ≤ 4 * B ^ 2 := by
    rw [div_le_iff₀ hσ, hsv]; push_cast; linarith
  have hocc : ∀ w : List ℕ, ∃ o, w <:+: T → o + w.length ≤ T.length ∧ sub T o w.length = w := by
    intro w
    by_cases h : w <:+: T
    · obtain ⟨o, h1, h2⟩ := infix_pos h; exact ⟨o, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose occ hocc using hocc
  have hoccI : ∀ w ∈ I, occ w + w.length ≤ T.length ∧ sub T (occ w) w.length = w := fun w hw => hocc w (hI.1 w hw).1
  -- few cuts in a short interval
  have hc : ∀ (a : ℤ) (l : ℕ), l ≤ 2 * m v → (ccuts D q a (a + l)).card ≤ R := by
    intro a l hl
    have h1 := ccuts_card hD q (a := a) (b := a + l) (by omega)
    rw [show ((a + l - a : ℤ) : ℝ) = (l : ℝ) by push_cast; ring] at h1
    have h2 : (l:ℝ) / ((3:ℝ) / 2) ^ (q / 2) ≤ 4 * B ^ 2 :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hl) hσ.le) hmr
    have : ((ccuts D q a (a + l)).card : ℝ) ≤ R := by linarith
    exact_mod_cast this
  let LL : Finset (List ℕ) := I.biUnion fun w => (ccuts D q (occ w) (occ w + w.length) ×ˢ
    ccuts D q (occ w) (occ w + w.length)).image fun z => wd D z.1 (z.2 - z.1).toNat
  have hLL : LL.card ≤ I.card * R ^ 2 := by
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun w hw => card_image_le.trans ?_
    rw [card_product, pow_two]
    have := hc (occ w) w.length (hI.1 w hw).2
    exact Nat.mul_le_mul this this
  have h1 := run_cost (C0 := 1300) (κ := fun w => 1300 + kap D b B K V (fun _ => ∅) m (v, w)) (LL := LL) (R := R)
    (N := R ^ 2) (by norm_num) (co v) S (GoodL.all fun c hc' => by
      obtain ⟨x, l, hbl, h0, hn, e, c1, c2⟩ := h.c1 v hv c hc'
      have hle : q ≤ 2 * (b * (v + 1)) := by
        have : b * v ≤ b * (v + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      by_cases hlm : l ≤ m v
      · obtain ⟨c3, c4⟩ := c1 hlm
        right; right
        have hx := Cut.down hbl.2.1 hle
        have hy := Cut.down hbl.2.2.1 hle
        obtain ⟨Z, -, z1, z2⟩ := short_row2 hD hT hI hoccI (by rw [hsv]; exact hs) hbl.1 h0 hn hx hy hlm
        refine ⟨Nat.le_add_right _ _, ?_, c4.trans (Nat.pow_le_pow_left (hc x l (by omega)) 2), fun p hp => ?_, Z,
          fun z hz => ?_, fun z hz => (c3 z).2 (z1 z hz).2, ?_⟩
        · rw [c3, e]
          exact ⟨x, x + l, hx, hy, by have := hbl.1; omega, le_rfl, le_rfl, by congr 1; omega⟩
        · obtain ⟨y, y', y1, y2, y3, y4, y5, rfl⟩ := (c3 p).1 hp
          refine (row_len hD y1 y2 y3 (by omega) (by omega) ?_).mono hS le_rfl
          have : ((y' - y : ℤ) : ℝ) / ((3:ℝ) / 2) ^ (q / 2) ≤ 4 * B ^ 2 := by
            refine le_trans (div_le_div_of_nonneg_right ?_ hσ.le) hmr
            exact_mod_cast (by omega : y' - y ≤ ((2 * m v : ℕ) : ℤ))
          linarith
        · obtain ⟨u, hu, y, y', y1, y2, y3, y4, y5, y6, y7⟩ := (z1 z hz).1
          obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
          simp only at y4 y5
          exact mem_biUnion.2 ⟨w, hw, mem_image.2 ⟨(y, y'), mem_product.2 ⟨mem_cc.2 ⟨y4, by omega, by omega, by omega, y1⟩,
            mem_cc.2 ⟨by omega, y5, by omega, y6, y2⟩⟩, y7⟩⟩
        · rw [e]; exact z2.mono (Set.union_subset_union_left _ hS) le_rfl
      · right; left
        refine ⟨c2 hlm, ?_⟩
        rw [e]
        have hco := coarse2 hD hb hB hKB hm hV hbl h0 hn hlm
        refine Made.mono (k := kap D b B K V (fun _ => ∅) m (v, wd D x l)) ?_ subset_rfl (Nat.le_add_left _ _)
        generalize wd D x l = w at hco
        unfold kap
        split_ifs with c1 c2 c3
        · refine Made.mono c1 (Set.union_subset hS ?_) le_rfl
          rintro u ⟨a, ha, -⟩
          exact absurd ha (notMem_empty _)
        · exact Made.mono c2.choose_spec.2.2.2.2.2.2 hS le_rfl
        · obtain ⟨j, k, X, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := c3.choose_spec
          have r6 : j / b = v := r6
          have r9 : w = _ := r9
          have hk := r7.le_mex
          have h3 := digits (w := X.map Prod.fst) hK2 (Nat.log K k) k (by omega)
            (Nat.lt_pow_succ_log_self (by omega) k)
          rw [← r9] at h3
          refine h3.mono ?_ r10
          rintro u ⟨a, i, a1, a2, a3, a4⟩
          have hj : j < b * V := by
            have e1 := Nat.lt_mul_div_succ j (show 0 < b by omega)
            rw [r6] at e1
            exact e1.trans_le (Nat.mul_le_mul_left _ hv)
          refine hS' (j, X) ((mem_pairs hD).2 ⟨hj, ?_, r8.trans hk⟩) r6 ⟨a, i, a1, a2, ?_, a4⟩
          · obtain ⟨y, l, -, hy, hX⟩ := r7
            rw [← hX]
            exact lb_mem hy (by omega)
          · have := Nat.log_mono_right (b := K) hk
            show i < Nat.log K (mex D j X) + 1
            omega
        · exfalso
          rcases hco with h3 | ⟨j, k, L, h3⟩ | ⟨x, l, j, k, X, h3⟩
          · exact c1 h3
          · exact c2 ⟨(j, k, L), h3⟩
          · exact c3 ⟨(x, l), j, k, X, h3⟩)
  have h2 := (Nat.le_add_right _ _).trans h1
  refine h2.trans (Nat.add_le_add (Nat.add_le_add_left ?_ _) ?_)
  · calc _ ≤ LL.card * (R ^ 2 * R) := Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ ≤ I.card * R ^ 2 * (R ^ 2 * R) := Nat.mul_le_mul_right _ hLL
      _ = _ := by ring
  · refine sum_le_sum_of_subset fun w hw => ?_
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (mem_filter.1 hw).1)
    obtain ⟨x, l, hbl, h0, hn, e, -⟩ := h.c1 v hv c hc'
    exact (Set.Finite.mem_toFinset _).2 ⟨x, l, hbl, h0, hn, e.symm⟩

/-- the state after `v` stages -/
def sts (K : ℕ) (tb : ℕ → List (List ℕ × ℕ)) (co : ℕ → List (List ℕ × List (List ℕ))) (v : ℕ) : St :=
  (List.range v).foldl (fun S v => run 1300 (co v) (run 1300 ((tb v).flatMap (tcmds K)) S)) []

theorem sts_succ (K : ℕ) (tb : ℕ → List (List ℕ × ℕ)) (co : ℕ → List (List ℕ × List (List ℕ))) (v : ℕ) :
    sts K tb co (v + 1) = run 1300 (co v) (run 1300 ((tb v).flatMap (tcmds K)) (sts K tb co v)) := by
  unfold sts; rw [List.range_succ, List.foldl_append]; rfl

theorem all_stages (h : Spec D hD b V K m tb co) {T : List ℕ} (hT : Text D T) {R R' : ℕ} {B : ℝ} (hb : 2 ≤ b)
    (hB : B = ((3:ℝ) / 2) ^ b) (hKB : B ≤ K) {s : ℕ → ℕ} {I : ℕ → Finset (List ℕ)}
    (hI : ∀ v, Covers T (s v) (m v) (I v))
    (hs : ∀ v, (s v:ℝ) ≤ 2 * B ^ v) (hm : ∀ v, B ^ 2 * B ^ v ≤ m v) (hm' : ∀ v, (m v : ℝ) ≤ 2 * B ^ 2 * B ^ v)
    (hR : 52 * B ^ 2 ≤ R) (hR' : 18 * B ≤ R') (hV : ∀ v', B ^ v' ≤ D.n → v' ≤ V) : ∀ v ≤ V,
    BW D (2 * (b * v)) ⊆ Av (sts K tb co v) ∧
    sz (sts K tb co v) ≤ ∑ i ∈ range v, (∑ p ∈ (Pairs D hD (b * V)).filter (fun p => p.1 / b = i),
        (K * (Nat.log K (mex D p.1 p.2) + 1)) * (R' + 2) + (I i).card * R ^ 5 +
      ∑ w ∈ (bw_finite hD (2 * (b * (i + 1)))).toFinset, (1300 + kap D b B K V (fun _ => ∅) m (i, w))) := by
  have hB94 : 9 / 4 ≤ B := by
    rw [hB]
    calc (9/4:ℝ) = (3/2) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb
  have hK1 : 1 ≤ K := by
    have : (1:ℝ) ≤ K := by linarith
    exact_mod_cast this
  intro v
  induction v with
  | zero =>
    intro _
    refine ⟨?_, by simp [sts, sz]⟩
    rintro w ⟨x, l, h, -, -, rfl⟩
    left
    have h1 := h.1
    rw [wd_length]
    by_contra hne
    exact h.2.2.2 1 (by omega) (by omega) (cut_zero _)
  | succ v ih =>
    intro hv
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hv' : v < V := by omega
    rw [sts_succ, sum_range_succ]
    have a1 := stage_tab h hv' (by omega) hB hR' hB94 hK1 i1
    have a2 := stage_co h hT hv' hb hB hKB (hI v) (hs v) (hm v) (hm' v) hR hV
      (i1.trans (run_av 1300 ((tb v).flatMap (tcmds K)) (sts K tb co v)).1)
      (fun p hp hpv => tab_avail h hv' hK1 _ hp hpv)
    refine ⟨fun w hw => ?_, by omega⟩
    obtain ⟨c, c1, rfl⟩ := h.c2 v hv' w hw
    exact (run_av 1300 _ _).2 c c1

end Grammar.Parts
