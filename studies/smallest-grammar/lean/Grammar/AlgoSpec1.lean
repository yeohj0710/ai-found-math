import Grammar.Algo3

/-! # The lists of the program are the partitions -/

open Classical

namespace Grammar.Parts

variable {D : Data ℕ} {T h : List ℕ} {n q q' : ℕ}

/-- `h` lists the heights of level `q` -/
def Agr (D : Data ℕ) (n q : ℕ) (h : List ℕ) : Prop := ∀ p : ℕ, p ≤ n → h.getD p 0 = H D q p

theorem mem_lvl (hA : Agr D n q' h) (hq : q ≤ q') (p : ℕ) : p ∈ lvl q n h ↔ p ≤ n ∧ Cut D q p := by
  unfold lvl
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff, Nat.lt_succ_iff]
  refine and_congr_right fun hp => ?_
  rw [hA p hp]; unfold Cut
  have h1 := H_low (D := D) hq p
  have h2 := H_le (D := D) q p
  omega

theorem lvl_sorted (q n : ℕ) (h : List ℕ) : (lvl q n h).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem nxc_spec (hn : D.n = n) (hA : Agr D n q' h) (hq : q ≤ q') {p : ℕ} (hp : Cut D q p) :
    ((nxc (lvl q n h) p : ℕ) : ℤ) = p + len D q p ∧ p < nxc (lvl q n h) p ∧ (p < n → nxc (lvl q n h) p ≤ n) := by
  have key : ∀ m : ℕ, p < m → Blk (H D q) q p (m - p) → ((m : ℕ) : ℤ) = p + len D q p := by
    intro m hm hb
    have := hb.unique (len_spec hp); omega
  unfold nxc
  rcases e : (lvl q n h).filter fun y => decide (p < y) with _ | ⟨m, l⟩
  · have hpn : n ≤ p := by
      by_contra hcon
      have : n ∈ (lvl q n h).filter fun y => decide (p < y) :=
        List.mem_filter.2 ⟨(mem_lvl hA hq n).2 ⟨le_rfl, cut_out (Or.inr (by rw [hn])) q⟩, by simp; omega⟩
      rw [e] at this; simp at this
    simp only [List.headD_nil]
    refine ⟨key (p + 1) (by omega) ?_, by omega, by omega⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨by omega, hp, cut_out (Or.inr (by omega)) q, by omega⟩
  · have h1 : m ∈ (lvl q n h).filter fun y => decide (p < y) := by rw [e]; simp
    obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
    obtain ⟨h4, h5⟩ := (mem_lvl hA hq m).1 h2
    have h3 : p < m := by simpa using h3
    simp only [List.headD_cons]
    refine ⟨key m h3 ⟨by omega, hp, by rw [show (p:ℤ) + ((m - p : ℕ) : ℤ) = m by omega]; exact h5, fun i i1 i2 i3 => ?_⟩, h3, fun _ => h4⟩
    have h6 : p + i ∈ (lvl q n h).filter fun y => decide (p < y) :=
      List.mem_filter.2 ⟨(mem_lvl hA hq _).2 ⟨by omega, by push_cast; exact i3⟩, by simp; omega⟩
    have h7 := (lvl_sorted q n h).filter fun y => decide (p < y)
    rw [e] at h6 h7
    rcases List.mem_cons.1 h6 with h8 | h8
    · omega
    · have := (List.pairwise_cons.1 h7).1 _ h8; omega

theorem nxc_len (hn : D.n = n) (hA : Agr D n q' h) (hq : q ≤ q') {p : ℕ} (hp : Cut D q p) :
    nxc (lvl q n h) p - p = len D q p := by
  have := (nxc_spec hn hA hq hp).1; omega

theorem pts_spec (hn : D.n = n) (hA : Agr D n q' h) (hq : q ≤ q') {p : ℕ} (hp : Cut D q p) (k : ℕ) :
    ((pts (lvl q n h) p k : ℕ) : ℤ) = pt D q p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold pts at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 := pt_cut hp k
    rw [← ih] at h1
    rw [(nxc_spec hn hA hq h1).1, ih]; rfl

/-- the letters agree -/
def Let (D : Data ℕ) (T : List ℕ) : Prop := ∀ p : ℕ, D.t p = T.getD p 0

theorem lbl_spec (hT : Let D T) (hA : Agr D n q h) {p l : ℕ} (hp : p + l ≤ n) : lbl T h p l = lab D (H D q) p l := by
  unfold lbl lab
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  rw [hA _ (by omega), ← hT]; push_cast; rfl

theorem actB_iff (hn : D.n = n) (hA : Agr D n q h) {y : ℕ} (hy : Cut D q y) :
    actB n (D.u (q / 2)) (lvl q n h) y = true ↔ Act D (H D q) q y (len D q y) := by
  unfold actB
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, nxc_len hn hA le_rfl hy]
  have h1 := len_spec hy
  have h2 := nxc_spec hn hA le_rfl hy
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨h1, h4, by omega, by have := h2.2.2 h3; omega⟩
  · rintro ⟨-, h4, h5, h6⟩
    have := h1.1
    exact ⟨by omega, h4⟩

theorem act_len {q : ℕ} {p : ℤ} {l : ℕ} (h : Act D (H D q) q p l) : l = len D q p := h.1.unique (len_spec h.1.2.1)

/-- the block before `p` -/
theorem prev_iff (hn : D.n = n) (hA : Agr D n q h) {p y : ℕ} (hy : Cut D q y) :
    nxc (lvl q n h) y = p ↔ y + len D q y = p := by
  have := (nxc_spec hn hA le_rfl hy).1; omega

theorem remR_iff (hn : D.n = n) (hT : Let D T) (hA : Agr D n q h) {p : ℕ} (hp : Cut D q p) :
    remR T h n (D.u (q / 2)) (lvl q n h) p = true ↔ RemRun D (H D q) q p := by
  unfold remR RemRun
  rw [Bool.and_eq_true, actB_iff hn hA hp, List.any_eq_true]
  constructor
  · rintro ⟨h1, y, hy, h2⟩
    simp only [Bool.and_eq_true, decide_eq_true_iff] at h2
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h2
    have hyc := ((mem_lvl hA le_rfl y).1 hy).2
    have h4 := (prev_iff hn hA hyc).1 h4
    have h5 := (actB_iff hn hA hyc).1 h5
    refine ⟨len D q y, len D q p, by rw [show (p:ℤ) - len D q y = y by omega]; exact h5, h1, ?_⟩
    rw [show (p:ℤ) - len D q y = y by omega]
    have b1 := h1.2.2.2
    rw [nxc_len hn hA le_rfl hp, lbl_spec hT hA (by omega), lbl_spec hT hA (by omega)] at h6
    rwa [show p - y = len D q y by omega] at h6
  · rintro ⟨l, l', h1, h2, h3⟩
    have e2 := act_len h2
    subst e2
    have b0 := h1.2.2.1
    have b1 := h1.1.1
    have b2 := h2.2.2.2
    have b3 := h2.1.1
    have e : (p:ℤ) - l = ((p - l : ℕ) : ℤ) := by omega
    rw [e] at h1 h3
    have e1 := act_len h1
    have hyc : Cut D q ((p - l : ℕ) : ℤ) := h1.1.2.1
    refine ⟨h2, p - l, (mem_lvl hA le_rfl _).2 ⟨by omega, hyc⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    refine ⟨⟨⟨by omega, (prev_iff hn hA hyc).2 (by omega)⟩, (actB_iff hn hA hyc).2 (e1 ▸ h1)⟩, ?_⟩
    rw [nxc_len hn hA le_rfl hp, lbl_spec hT hA (by omega), lbl_spec hT hA (by omega), show p - (p - l) = l by omega]
    exact h3

theorem remG_iff (hn : D.n = n) (hT : Let D T) (hA : Agr D n q h) {L O : List Lb} (hρ : D.ρ (q / 2) = rkB L O) {p : ℕ}
    (hp : Cut D q p) : remG T h n (D.u (q / 2)) (lvl q n h) L O p = true ↔ RemGrp D (H D q) q p := by
  unfold remG RemGrp
  rw [Bool.and_eq_true, actB_iff hn hA hp, List.any_eq_true, hρ]
  -- the block after the next cut
  have hz := nxc_spec hn hA le_rfl hp
  have hzc : Cut D q ((nxc (lvl q n h) p : ℕ) : ℤ) := by
    rw [hz.1]; exact (len_spec hp).2.2.1
  have third : ∀ y : ℕ, Cut D q y → y + len D q y = p → Act D (H D q) q p (len D q p) →
      ((actB n (D.u (q / 2)) (lvl q n h) (nxc (lvl q n h) p) &&
      (decide (rkB L O (lbl T h p (nxc (lvl q n h) p - p)) < rkB L O (lbl T h y (p - y))) &&
       decide (rkB L O (lbl T h p (nxc (lvl q n h) p - p)) < rkB L O (lbl T h (nxc (lvl q n h) p)
         (nxc (lvl q n h) (nxc (lvl q n h) p) - nxc (lvl q n h) p))))) = true ↔
      ∃ l'' : ℕ, Act D (H D q) q (p + len D q p) l'' ∧
        rkB L O (lab D (H D q) p (len D q p)) < rkB L O (lab D (H D q) (p - len D q y) (len D q y)) ∧
        rkB L O (lab D (H D q) p (len D q p)) < rkB L O (lab D (H D q) (p + len D q p) l'')) := by
    intro y hy e hact
    have b2 := hact.2.2.2
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, actB_iff hn hA hzc,
      nxc_len hn hA le_rfl hp, nxc_len hn hA le_rfl hzc, lbl_spec hT hA (by omega), lbl_spec hT hA (by omega),
      show p - y = len D q y by omega, show (p:ℤ) - len D q y = y by omega, ← hz.1]
    constructor
    · rintro ⟨g1, g2, g3⟩
      have := g1.2.2.2
      rw [lbl_spec hT hA (by omega)] at g3
      exact ⟨_, g1, g2, g3⟩
    · rintro ⟨l'', g1, g2, g3⟩
      have e2 := act_len g1
      subst e2
      have := g1.2.2.2
      rw [lbl_spec hT hA (by omega)]
      exact ⟨g1, g2, g3⟩
  constructor
  · rintro ⟨h1, y, hy, h2⟩
    simp only [Bool.and_eq_true (a := _ && _) (b := !_), Bool.and_eq_true (a := decide _ && decide _),
      Bool.and_eq_true (a := decide (y < p)), decide_eq_true_iff, Bool.not_eq_true'] at h2
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h2
    have hyc := ((mem_lvl hA le_rfl y).1 hy).2
    have h4 := (prev_iff hn hA hyc).1 h4
    have h5 := (actB_iff hn hA hyc).1 h5
    refine ⟨len D q y, len D q p, by rw [show (p:ℤ) - len D q y = y by omega]; exact h5, h1, fun hcon => ?_⟩
    rw [(third y hyc h4 h1).2 hcon] at h6
    exact absurd h6 (by simp)
  · rintro ⟨l, l', h1, h2, h3⟩
    have e2 := act_len h2
    subst e2
    have b0 := h1.2.2.1
    have b1 := h1.1.1
    have e : (p:ℤ) - l = ((p - l : ℕ) : ℤ) := by omega
    rw [e] at h1
    have e1 := act_len h1
    have hyc : Cut D q ((p - l : ℕ) : ℤ) := h1.1.2.1
    have b3 := h2.1.1
    have b2 := h2.2.2.2
    have e3 : (p - l) + len D q ((p - l : ℕ) : ℤ) = p := by omega
    refine ⟨h2, p - l, (mem_lvl hA le_rfl _).2 ⟨by omega, hyc⟩, ?_⟩
    simp only [Bool.and_eq_true (a := _ && _) (b := !_), Bool.and_eq_true (a := decide _ && decide _),
      Bool.and_eq_true (a := decide (p - l < p)), decide_eq_true_iff, Bool.not_eq_true']
    refine ⟨⟨⟨by omega, (prev_iff hn hA hyc).2 e3⟩, (actB_iff hn hA hyc).2 (e1 ▸ h1)⟩, ?_⟩
    rw [Bool.eq_false_iff]
    intro hcon
    obtain ⟨l'', g1, g2, g3⟩ := (third (p - l) hyc e3 h2).1 hcon
    rw [← e1] at g2
    exact h3 ⟨l'', g1, g2, g3⟩

theorem hn_agr (hA : Agr D n q h) {rem : ℕ → Bool}
    (hr : ∀ p : ℕ, p ≤ n → Cut D q p → (rem p = true ↔ Rem D (H D q) q p)) : Agr D n (q + 1) (hn n q h rem) := by
  intro p hp
  unfold hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some,
    hA p hp, H_succ]
  by_cases h1 : H D q p = q + 1
  · have h2 := hr p hp h1
    by_cases h3 : Rem D (H D q) q p
    · rw [if_neg (fun h => h.2 h3), h2.2 h3]; simp
    · have h4 : rem p = false := by rw [Bool.eq_false_iff]; exact fun h => h3 (h2.1 h)
      rw [if_pos ⟨h1, h3⟩, h4, decide_eq_true h1]; rfl
  · rw [if_neg (fun h => h1 h.1), decide_eq_false h1]; rfl

/-! ## The data of the program -/

section
variable (T : List ℕ) (P : ℕ) (pw : List ℕ) (M Z : ℕ)

/-- the heights at level `2j+1` -/
def oh (j : ℕ) : List ℕ := oddH T T.length (uB P j) j (hs T T.length P pw M Z j)

def oL (j : ℕ) : List Lb := labs T (oh T P pw M Z j) T.length (lvl (2 * j + 1) T.length (oh T P pw M Z j))

def oO (j : ℕ) : List Lb :=
  colB T (oh T P pw M Z j) T.length (lvl (2 * j + 1) T.length (oh T P pw M Z j)) pw M Z (oL T P pw M Z j)

noncomputable def Dt : Data ℕ :=
  ⟨fun i => T.getD i.toNat 0, T.length, fun j => ⌊((3:ℝ) / 2) ^ j⌋₊, fun j => rkB (oL T P pw M Z j) (oO T P pw M Z j)⟩

theorem dt_let : Let (Dt T P pw M Z) T := fun p => by simp [Dt]
theorem dt_scaled : Scaled (Dt T P pw M Z) := fun _ => rfl
theorem dt_text : Text (Dt T P pw M Z) T := ⟨rfl, fun i hi => by simp [Dt, List.getD_eq_getElem?_getD, hi]⟩
end

theorem floor_pow (j : ℕ) : ⌊((3:ℝ) / 2) ^ j⌋₊ = 3 ^ j / 2 ^ j := by
  rw [div_pow, ← Nat.floor_div_eq_div (K := ℝ)]; push_cast; rfl

theorem uB_eq {P j : ℕ} (hP : 3 ^ j ≤ P) : uB P j = 3 ^ j / 2 ^ j := by
  have h1 : 1 ≤ P := (Nat.one_le_pow _ _ (by norm_num)).trans hP
  have h2 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) _
  unfold uB
  rw [cpow_eq h1 (by norm_num), cpow_eq h1 (by norm_num), min_eq_left hP, min_eq_left (h2.trans hP)]

theorem hs_agr {T : List ℕ} {P : ℕ} {pw : List ℕ} {M Z J : ℕ} (hP : ∀ j < J, 3 ^ j ≤ P) :
    ∀ j ≤ J, Agr (Dt T P pw M Z) T.length (2 * j) (hs T T.length P pw M Z j) ∧
      (j < J → Agr (Dt T P pw M Z) T.length (2 * j + 1) (oh T P pw M Z j)) := by
  have hodd : ∀ j < J, Agr (Dt T P pw M Z) T.length (2 * j) (hs T T.length P pw M Z j) →
      Agr (Dt T P pw M Z) T.length (2 * j + 1) (oh T P pw M Z j) := by
    intro j hj hA
    refine hn_agr hA fun p hp hc => ?_
    have h1 := remR_iff (D := Dt T P pw M Z) rfl (dt_let T P pw M Z) hA hc
    have hu : (Dt T P pw M Z).u (2 * j / 2) = uB P j := by
      rw [show 2 * j / 2 = j by omega, uB_eq (hP j hj)]; exact floor_pow j
    rw [hu] at h1
    refine Iff.trans h1 ?_
    unfold Rem; rw [if_pos (by omega)]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : Agr (Dt T P pw M Z) T.length (2 * 0) (hs T T.length P pw M Z 0) := by
      intro p hp
      simp [hs, H, Nat.lt_succ_of_le hp]
    exact ⟨h0, fun hj => hodd 0 hj h0⟩
  | succ j ih =>
    intro hj
    have hA := (ih (by omega)).2 (by omega)
    have h2 : Agr (Dt T P pw M Z) T.length (2 * (j + 1)) (hs T T.length P pw M Z (j + 1)) := by
      have e : hs T T.length P pw M Z (j + 1) = evH T T.length (uB P j) j pw M Z (oh T P pw M Z j) := by
        unfold oh hs; rw [List.range_succ, List.foldl_append]; rfl
      rw [e]
      refine hn_agr hA fun p hp hc => ?_
      have h1 := remG_iff (D := Dt T P pw M Z) rfl (dt_let T P pw M Z) hA (L := oL T P pw M Z j) (O := oO T P pw M Z j)
        (by rw [show (2 * j + 1) / 2 = j by omega]; rfl) hc
      have hu : (Dt T P pw M Z).u ((2 * j + 1) / 2) = uB P j := by
        rw [show (2 * j + 1) / 2 = j by omega, uB_eq (hP j (by omega))]; exact floor_pow j
      rw [hu] at h1
      refine Iff.trans h1 ?_
      unfold Rem; rw [if_neg (by omega)]
    exact ⟨h2, fun hj' => hodd (j + 1) hj' h2⟩

end Grammar.Parts
