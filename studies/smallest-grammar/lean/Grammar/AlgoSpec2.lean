import Grammar.AlgoSpec1

/-! # The lists of the program satisfy the specifications -/

namespace Grammar

theorem patsB_pos {w : ℕ} {b : Bool} {a : List Lb} (h : a.Nodup) :
    patsB w b a = (List.range (a.length + 1)).map fun i =>
      (w, (List.range a.length).flatMap fun t => ((a.drop t).take 1).map fun x => (x, cond (decide (i ≤ t)) b (!b))) := by
  unfold patsB; rw [decide_eq_true ((nodup_iff a).1 h), cond_true]

theorem patsB_neg {w : ℕ} {b : Bool} {a : List Lb} (h : ¬ a.Nodup) : patsB w b a = [] := by
  unfold patsB; rw [decide_eq_false (fun h' => h ((nodup_iff a).2 h')), cond_false]

theorem memB_dec (x : Lb) (l : List Lb) (d : Decidable (x ∈ l)) : memB x l = @decide _ d := by
  rw [Bool.eq_iff_iff, memB_iff, decide_eq_true_iff]

end Grammar

open Classical

namespace Grammar.Parts

theorem greedyB_eq (inst : DecidableEq Lb) (pw : List ℕ) (w Z : ℕ) (seqs : List (List Lb)) (L : List Lb) :
    greedyB pw (clsB w Z seqs) L = @greedy Lb inst pw (@cls Lb inst (wt w Z) seqs) L := by
  have e1 : clsB w Z seqs = @cls Lb inst (wt w Z) seqs := by
    unfold clsB cls
    refine List.flatMap_congr fun a _ => ?_
    have hw : ∀ k, wtB w Z k = wt w Z k := by
      intro k; unfold wtB wt; by_cases h : k < w
      · simp only [h, decide_true, cond_true, if_true]; ring
      · simp [h]
    have hp : ∀ (u : ℕ) (b : Bool) (a : List Lb), patsB u b a = @pats Lb inst u b a := by
      intro u b a
      unfold pats
      by_cases h : a.Nodup
      · rw [if_pos h, patsB_pos h]
        refine List.map_congr_left fun i _ => ?_
        congr 1
        refine List.flatMap_congr fun t _ => ?_
        have : (a.drop t).take 1 = (a[t]?).toList := by
          rcases h2 : a[t]? with _ | x
          · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 h2)]; rfl
          · obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
            rw [List.drop_eq_getElem_cons h3, h4]; rfl
        rw [this]
        refine List.map_congr_left fun x _ => ?_
        by_cases h3 : i ≤ t <;> simp [h3]
      · rw [if_neg h, patsB_neg h]
    rw [hp, hp, hw]; rfl
  rw [e1]
  generalize @cls Lb inst (wt w Z) seqs = cs
  have e2 : ∀ A O : List Lb, potB pw cs A O = @pot Lb inst pw cs A O := by
    intro A O
    unfold potB pot
    congr 1
    refine List.map_congr_left fun c _ => ?_
    unfold cvalB cval
    simp only [Bool.cond_eq_ite]
    congr! <;> exact memB_dec _ _ _
  unfold greedyB greedy
  congr 2
  funext s x
  unfold gstep
  simp only [e2, Bool.cond_decide]

variable {T : List ℕ} {P : ℕ} {pw : List ℕ} {M Z J : ℕ}

/-- a label computed by the program -/
theorem lbl_lb {D : Data ℕ} {h : List ℕ} {n q : ℕ} (hn : D.n = n) (hT : Let D T) (hA : Agr D n q h) {p : ℕ} (hp : Cut D q p)
    (hpn : p < n) : lbl T h p (nxc (lvl q n h) p - p) = lb D q p 0 := by
  have h1 := nxc_spec hn hA le_rfl hp
  have h2 := h1.2.2 hpn
  rw [nxc_len hn hA le_rfl hp, lbl_spec hT hA (by omega)]; rfl

theorem win_pts {D : Data ℕ} {h : List ℕ} {n q q' : ℕ} (hn : D.n = n) (hA : Agr D n q' h) (hq : q ≤ q') {p : ℕ} (hp : Cut D q p) {k : ℕ}
    (hk : 1 ≤ k) (hle : pts (lvl q n h) p k ≤ n) : Win D q k p (pts (lvl q n h) p k - p) := by
  have h1 := pts_spec hn hA hq hp k
  have h2 : (p:ℤ) < pt D q p k := (pt_mono hp) hk
  have e : (p:ℤ) + ((pts (lvl q n h) p k - p : ℕ) : ℤ) = pt D q p k := by omega
  refine ⟨by omega, by omega, by omega, hp, by rw [e]; exact pt_cut hp k, ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [e, pt_count hp i]

theorem colOrd (hP : ∀ j < J, 3 ^ j ≤ P) (hpw : ∀ r, r ≤ M → pw.getD r 0 = 2 ^ (M - r)) {j : ℕ} (hj : j < J) :
    ∃ L seqs, ColOrd (Dt T P pw M Z) j M Z pw L seqs := by
  have hA := (hs_agr (T := T) (pw := pw) (M := M) (Z := Z) hP j hj.le).2 hj
  set D := Dt T P pw M Z with hD
  have hn : D.n = T.length := rfl
  have hT : Let D T := dt_let T P pw M Z
  set h := oh T P pw M Z j
  set q := 2 * j + 1
  have hblk : ∀ a, a ∈ oL T P pw M Z j ↔ a ∈ Wset D q 1 := by
    intro a
    unfold oL labs
    rw [(ddp_spec _).2.1, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
      have h2 : p < T.length := by simpa using h2
      have hc := ((mem_lvl hA le_rfl p).1 h1).2
      have h3 := nxc_spec hn hA le_rfl hc
      have h4 := h3.2.2 h2
      rw [lbl_lb hn hT hA hc h2]
      refine ⟨p, len D q p, blk_win (len_spec hc) (by omega) (by rw [hn]; omega), rfl⟩
    · rintro ⟨x, l, hw, rfl⟩
      have h1 := hw.1
      have h2 := hw.2.1
      have h3 := hw.2.2.1
      obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      have hc := hw.2.2.2.1
      have hpn : p < T.length := by rw [hn] at h2; omega
      refine ⟨p, List.mem_filter.2 ⟨(mem_lvl hA le_rfl p).2 ⟨by omega, hc⟩, by simpa using hpn⟩, ?_⟩
      rw [lbl_lb hn hT hA hc hpn, (win_blk hw).unique (len_spec hc)]; rfl
  refine ⟨oL T P pw M Z j, sqs T h T.length (lvl q T.length h) (2 * M), (ddp_spec _).1, hblk, (ddp_spec _).1, fun a => ?_, hpw, ?_⟩
  · unfold sqs
    rw [(ddp_spec _).2.1, List.mem_flatMap]
    have lab_i : ∀ (p k : ℕ), Cut D q p → pts (lvl q T.length h) p k ≤ T.length → ((List.range k).map fun i =>
        lbl T h (pts (lvl q T.length h) p i) (nxc (lvl q T.length h) (pts (lvl q T.length h) p i) - pts (lvl q T.length h) p i)) =
        lseq D q p k := by
      intro p k hc hle
      unfold lseq
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      have h1 := pts_spec hn hA le_rfl hc i
      have h2 := pts_spec hn hA le_rfl hc k
      have h3 : pt D q p i < pt D q p k := (pt_mono hc) hi
      have h4 := pt_cut hc i
      rw [← h1] at h4
      rw [lbl_lb hn hT hA h4 (by omega), h1]; rfl
    constructor
    · rintro ⟨p, hp, h1⟩
      obtain ⟨k, hk, h2⟩ := List.mem_flatMap.1 h1
      have hc := ((mem_lvl hA le_rfl p).1 (List.mem_filter.1 hp).1).2
      by_cases h3 : 2 ≤ k ∧ pts (lvl q T.length h) p k ≤ T.length
      · rw [decide_eq_true h3.1, decide_eq_true h3.2] at h2
        have h2 := List.mem_singleton.1 h2
        rw [lab_i p k hc h3.2] at h2
        exact ⟨k, h3.1, by have := List.mem_range.1 hk; omega, p, _, win_pts hn hA le_rfl hc (by omega) h3.2, h2.symm⟩
      · have : (decide (2 ≤ k) && decide (pts (lvl q T.length h) p k ≤ T.length)) = false := by
          rw [Bool.eq_false_iff]; simpa using h3
        rw [this] at h2; simp at h2
    · rintro ⟨k, k1, k2, x, l, hw, rfl⟩
      have h1 := hw.1
      have h2 := hw.2.1
      have h3 := hw.2.2.1
      obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      have hc := hw.2.2.2.1
      have hpn : p < T.length := by rw [hn] at h2; omega
      have h4 : pts (lvl q T.length h) p k ≤ T.length := by
        have := pts_spec hn hA le_rfl hc k
        have h5 : pt D q p k = _ := hw.end_
        rw [hn] at h2; omega
      refine ⟨p, List.mem_filter.2 ⟨(mem_lvl hA le_rfl p).2 ⟨by omega, hc⟩, by simpa using hpn⟩,
        List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), ?_⟩⟩
      rw [decide_eq_true k1, decide_eq_true h4]
      exact List.mem_singleton.2 (lab_i p k hc h4).symm
  · show rkB (oL T P pw M Z j) (oO T P pw M Z j) = _
    funext x
    unfold rkB rk
    congr 1
    · exact idxOf_beq _ _ _ _
    · have : oO T P pw M Z j = greedyB pw (clsB (2 * M) Z (sqs T h T.length (lvl q T.length h) (2 * M))) (oL T P pw M Z j) := rfl
      rw [this, greedyB_eq (fun a b => propDecidable (a = b))]
      by_cases h1 : x ∈ @greedy Lb (fun a b => propDecidable (a = b)) pw (@cls Lb (fun a b => propDecidable (a = b)) (wt (2 * M) Z)
        (sqs T h T.length (lvl q T.length h) (2 * M))) (oL T P pw M Z j)
      · rw [memB_iff.2 h1, cond_true, if_pos (by convert h1)]
      · rw [Bool.eq_false_iff.2 (fun h => h1 (memB_iff.1 h)), cond_false, if_neg (by convert h1)]

/-! ## The command lists -/

section
variable {D : Data ℕ} {h : List ℕ} {Q : ℕ}

theorem pwB_eq (w : List ℕ) (k : ℕ) : pwB w k = Grammar.pw w k := by unfold pwB Grammar.pw; rw [List.flatMap_id']

theorem sb_eq (hT : Text D T) {p l : ℕ} (hp : p + l ≤ T.length) : sb T p l = wd D p l := by
  have := hT.sub hp; unfold wd; exact this

theorem lgc_eq {K k : ℕ} (hK : 2 ≤ K) (hk : 1 ≤ k) : lgc K k = Nat.log K k + 1 := by
  have h1 : Nat.log K k < k := by
    have := Nat.pow_log_le_self K (show k ≠ 0 by omega)
    exact (Nat.lt_pow_self (by omega)).trans_le this
  refine cnt_eq (by omega) fun i _ => ?_
  rw [decide_eq_true_iff, cpow_eq (by omega) (by omega), min_le_iff, Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by omega) (by omega)]
  constructor
  · rintro (h | h)
    · exact h
    · omega
  · exact Or.inl

theorem tcB_eq {P K : ℕ} (hP : 1 ≤ P) (hK : 1 ≤ K) {x : List ℕ × ℕ} (hx : ∀ i < x.2, K ^ i ≤ P) : tcB P K x = tcmds K x := by
  unfold tcB tcmds
  congr 1
  refine List.flatMap_congr fun i hi => List.map_congr_left fun a _ => ?_
  rw [pwB_eq, cpow_eq hP hK, min_eq_left (hx i (List.mem_range.1 hi))]

/-- a computed block -/
theorem bl_spec (hn : D.n = T.length) (hA : Agr D T.length Q h) {q : ℕ} (hq : q ≤ Q) {x : ℕ}
    (hx : x ∈ (lvl q T.length h).filter fun x => decide (x < T.length)) :
    Cut D q x ∧ x < T.length ∧ bl q T.length h x = len D q x ∧ Blk (H D q) q x (bl q T.length h x) ∧
      x + bl q T.length h x ≤ T.length ∧ nxc (lvl q T.length h) x = x + bl q T.length h x := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
  have h2 : x < T.length := by simpa using h2
  have hc := ((mem_lvl hA hq x).1 h1).2
  have e := nxc_len hn hA hq hc
  have h3 := nxc_spec hn hA hq hc
  have h4 := h3.2.2 h2
  unfold bl
  exact ⟨hc, h2, e, e ▸ len_spec hc, by omega, by omega⟩

theorem mem_blocks (hn : D.n = T.length) (hA : Agr D T.length Q h) {q : ℕ} (hq : q ≤ Q) {x : ℕ} {l : ℕ}
    (hb : Blk (H D q) q x l) (hx : x + l ≤ T.length) :
    x ∈ (lvl q T.length h).filter (fun x => decide (x < T.length)) ∧ bl q T.length h x = l := by
  have := hb.1
  have h1 : x ∈ (lvl q T.length h).filter (fun x => decide (x < T.length)) :=
    List.mem_filter.2 ⟨(mem_lvl hA hq x).2 ⟨by omega, hb.2.1⟩, by simp; omega⟩
  refine ⟨h1, ?_⟩
  rw [(bl_spec hn hA hq h1).2.2.1]
  exact (len_spec hb.2.1).unique hb

theorem prts_spec (hT : Text D T) (hA : Agr D T.length Q h) {q : ℕ} (hq : q ≤ Q) {x l : ℕ} (hx : x + l ≤ T.length) :
    (∀ p, p ∈ prts T (lvl q T.length h) x (x + l) ↔ p ∈ Part D q x l) ∧
      (prts T (lvl q T.length h) x (x + l)).length ≤ (ccuts D q x (x + l)).card ^ 2 := by
  have hn : D.n = T.length := hT.1
  set S := (lvl q T.length h).filter fun y => decide (x ≤ y) && decide (y ≤ x + l) with hS
  have hmem : ∀ y, y ∈ S ↔ Cut D q y ∧ x ≤ y ∧ y ≤ x + l := by
    intro y
    rw [hS, List.mem_filter, mem_lvl hA hq, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, h1⟩, h2, h3⟩
  have hp : prts T (lvl q T.length h) x (x + l) = S.flatMap fun y => (S.filter fun y' => decide (y < y')).map fun y' => sb T y (y' - y) := rfl
  constructor
  · intro p
    rw [hp, List.mem_flatMap]
    constructor
    · rintro ⟨y, hy, h1⟩
      obtain ⟨y', h2, rfl⟩ := List.mem_map.1 h1
      obtain ⟨h3, h4⟩ := List.mem_filter.1 h2
      have h4 : y < y' := by simpa using h4
      obtain ⟨a1, a2, a3⟩ := (hmem y).1 hy
      obtain ⟨b1, b2, b3⟩ := (hmem y').1 h3
      refine ⟨y, y', a1, b1, by omega, by omega, by omega, ?_⟩
      rw [sb_eq hT (by omega)]; congr 1; omega
    · rintro ⟨c, c', c1, c2, c3, c4, c5, rfl⟩
      obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c by omega)
      obtain ⟨y', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c' by omega)
      refine ⟨y, (hmem y).2 ⟨c1, by omega, by omega⟩, List.mem_map.2 ⟨y', List.mem_filter.2
        ⟨(hmem y').2 ⟨c2, by omega, by omega⟩, by simp; omega⟩, ?_⟩⟩
      rw [sb_eq hT (by omega)]; congr 1; omega
  · have h1 : S.length ≤ (ccuts D q x (x + l)).card := by
      have hnd : S.Nodup := (List.Pairwise.filter _ (lvl_sorted q T.length h)).imp fun h => Nat.ne_of_lt h
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_le_card_of_injOn (fun y : ℕ => (y : ℤ)) (fun y hy => ?_) (fun a _ b _ h => by simpa using h)
      obtain ⟨a1, a2, a3⟩ := (hmem y).1 (List.mem_toFinset.1 hy)
      show (y : ℤ) ∈ (ccuts D q x (x + l) : Set ℤ)
      exact Finset.mem_coe.2 (mem_cc.2 ⟨by omega, by omega, by omega, by omega, a1⟩)
    rw [hp, List.length_flatMap, pow_two]
    refine le_trans (List.sum_le_card_nsmul _ S.length fun m hm => ?_) (by
      rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul h1 h1)
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hm
    rw [List.length_map]; exact List.length_filter_le _ _

theorem spec_lists (hD : Scaled D) (hT : Text D T) (hA : Agr D T.length (2 * J) h) {b V K : ℕ} (hb : 0 < b) (hbV : b * V ≤ J) (hK : 2 ≤ K)
    (m : ℕ → ℕ) : Spec D hD b V K m (tblB (2 ^ 14) T T.length h b K) (fun v => cobB T T.length h b (m v) v) := by
  have hn : D.n = T.length := hT.1
  have hlev : ∀ v < V, b * (v + 1) ≤ J := fun v hv => (Nat.mul_le_mul_left b hv).trans hbV
  refine ⟨fun v hv x hx => ?_, fun v hv p hp hpv => ?_, fun v hv c hc => ?_, fun v hv w hw => ?_⟩
  · have hl := hlev v hv
    rw [Nat.mul_succ] at hl
    unfold tblB at hx
    obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
    have hi := List.mem_range.1 hi
    set j := b * v + i
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := bl_spec hn hA (show 2 * j + 1 ≤ 2 * J by omega) hy
    have hy' : y ∈ (lvl (2 * j) T.length h).filter fun x => decide (x < T.length) :=
      List.mem_filter.2 ⟨(mem_lvl hA (by omega) y).2 ⟨by omega, a1.of_succ⟩, by simpa using a2⟩
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bl_spec hn hA (show 2 * j ≤ 2 * J by omega) hy'
    set l := bl (2 * j + 1) T.length h y
    have hw : Win D (2 * j) ((cuts D (2 * j) y (y + l)).card + 1) y l :=
      ⟨by omega, by rw [hn]; omega, a4.1, a1.of_succ, Cut.of_succ a4.2.2.1, rfl⟩
    obtain ⟨r1, r2⟩ := run_word (by omega) a4 hw
    set k := (cuts D (2 * j) y (y + l)).card + 1
    rw [← b3] at r1
    have hk : l / bl (2 * j) T.length h y = k := by rw [r1]; exact Nat.mul_div_cancel _ b4.1
    rw [hk] at hx
    by_cases h14 : 2 ^ 14 ≤ k
    swap
    · rw [decide_eq_false h14] at hx; simp at hx
    rw [decide_eq_true h14] at hx
    have hx := List.mem_singleton.1 hx
    have hR : Run D j (lb D (2 * j) y 0) k := ⟨y, l, a4, hw, rfl⟩
    have hjv : j / b = v := by
      rw [Nat.div_eq_iff hb]; constructor
      · rw [mul_comm]; omega
      · rw [mul_comm]; omega
    have hjV : j < b * V := by
      have := Nat.mul_le_mul_left b hv
      rw [Nat.mul_succ] at this; omega
    refine ⟨(j, lb D (2 * j) y 0), (mem_pairs hD).2 ⟨hjV, lb_mem hw (by omega), h14.trans hR.le_mex⟩, hjv, ?_, ?_, ?_⟩
    · rw [hx]
      show sb T y (bl (2 * j) T.length h y) = _
      rw [sb_eq hT b5, b3]; exact (wd_lab _ _ _).symm
    · rw [hx, lgc_eq hK (by omega)]; omega
    · rw [hx, lgc_eq hK (by omega)]
      exact Nat.add_le_add_right (Nat.log_mono_right hR.le_mex) 1
  · obtain ⟨p1, p2, p3⟩ := (mem_pairs hD).1 hp
    obtain ⟨y, l, hbl, hw, hX⟩ := mex_run (D := D) (j := p.1) (X := p.2) (by omega)
    obtain ⟨j, X⟩ := p
    simp only at *
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hw.1
    have hyl : y + l ≤ T.length := by have := hw.2.1; rw [hn] at this; omega
    obtain ⟨c1, c2⟩ := mem_blocks hn hA (show 2 * j + 1 ≤ 2 * J by omega) hbl hyl
    have hlen := len_spec hw.2.2.2.1
    have hk : 1 ≤ mex D j X := by omega
    obtain ⟨r1, r2⟩ := run_word (by omega) hbl hw
    have hle : len D (2 * j) y ≤ l := by rw [r1]; exact Nat.le_mul_of_pos_left _ hk
    obtain ⟨d1, d2⟩ := mem_blocks hn hA (show 2 * j ≤ 2 * J by omega) hlen (by omega)
    have hdiv : l / len D (2 * j) y = mex D j X := by
      conv_lhs => rw [r1]
      exact Nat.mul_div_cancel _ hlen.1
    have e1 := Nat.mul_div_le j b
    have e2 := Nat.lt_mul_div_succ j hb
    rw [hpv] at e1 e2
    rw [Nat.mul_succ] at e2
    unfold tblB
    refine List.mem_flatMap.2 ⟨j - b * v, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨y, ?_⟩⟩
    rw [show b * v + (j - b * v) = j by omega]
    refine ⟨c1, ?_⟩
    rw [c2, d2, hdiv, decide_eq_true p3]
    refine List.mem_singleton.2 ?_
    rw [sb_eq hT (by omega), lgc_eq hK hk, ← hX]
    congr 1; exact wd_lab _ _ _
  · have hl := hlev v hv
    unfold cobB at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := bl_spec hn hA (show 2 * (b * (v + 1)) ≤ 2 * J by omega) hx
    have hl2 : b * v ≤ J := by rw [Nat.mul_succ] at hl; omega
    refine ⟨x, bl (2 * (b * (v + 1))) T.length h x, a4, by omega, by rw [hn]; omega, sb_eq hT a5, fun hm => ?_, fun hm => ?_⟩
    · simp only [decide_eq_true hm, cond_true]
      rw [a6]
      exact prts_spec hT hA (by omega) a5
    · simp only [decide_eq_false hm, cond_false]
  · have hl := hlev v hv
    obtain ⟨x, l, hbl, h0, hxl, rfl⟩ := hw
    obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hxl : x + l ≤ T.length := by rw [hn] at hxl; omega
    obtain ⟨c1, c2⟩ := mem_blocks hn hA (show 2 * (b * (v + 1)) ≤ 2 * J by omega) hbl hxl
    refine ⟨_, List.mem_map_of_mem c1, ?_⟩
    show sb T x (bl (2 * (b * (v + 1))) T.length h x) = _
    rw [c2, sb_eq hT hxl]

end

end Grammar.Parts
