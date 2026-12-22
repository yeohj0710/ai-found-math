import Grammar.Global
import Grammar.Cover
import Grammar.Avail

/-! # Words of blocks, and short rows (Lemma 4.1) -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

/-- the string of `[x, x+l)` -/
def wd (D : Data α) (x : ℤ) (l : ℕ) : List α := (List.range l).map fun i : ℕ => D.t (x + i)

@[simp] theorem wd_length (x : ℤ) (l : ℕ) : (wd D x l).length = l := by simp [wd]

theorem wd_add (x : ℤ) (l l' : ℕ) : wd D x (l + l') = wd D x l ++ wd D (x + l) l' := by
  unfold wd
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.cast_add, add_assoc]

theorem wd_lab (h : ℤ → ℕ) (x : ℤ) (l : ℕ) : (lab D h x l).map Prod.fst = wd D x l := by
  simp [lab, wd, Function.comp_def]

theorem wd_congr {x y : ℤ} {l : ℕ} (h : ∀ i : ℕ, i < l → D.t (x + i) = D.t (y + i)) :
    wd D x l = wd D y l := List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

/-- the words of the blocks of level `q` -/
def BW (D : Data α) (q : ℕ) : Set (List α) :=
  {w | ∃ x l, Blk (H D q) q x l ∧ 0 ≤ x ∧ x + l ≤ D.n ∧ wd D x l = w}

theorem blk_win {q : ℕ} {x : ℤ} {l : ℕ} (h : Blk (H D q) q x l) (h0 : 0 ≤ x) (hn : x + l ≤ D.n) :
    Win D q 1 x l := by
  refine ⟨h0, hn, h.1, h.2.1, h.2.2.1, ?_⟩
  rw [Nat.add_eq_right, card_eq_zero]
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cuts.1 hy
  have := h.2.2.2 (y - x).toNat (by omega) (by omega)
  rw [show x + ((y - x).toNat : ℤ) = y by omega] at this
  exact this h3

theorem win_blk {q : ℕ} {x : ℤ} {l : ℕ} (h : Win D q 1 x l) : Blk (H D q) q x l := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := h
  refine ⟨h3, h4, h5, fun i h1 h2 h7 => ?_⟩
  have : x + (i:ℤ) ∈ cuts D q x (x + l) := mem_cuts.2 ⟨⟨by omega, by omega⟩, h7⟩
  have := card_pos.2 ⟨_, this⟩
  omega

theorem bw_eq (q : ℕ) : BW D q = (fun w => w.map Prod.fst) '' Wset D q 1 := by
  ext w
  constructor
  · rintro ⟨x, l, h1, h2, h3, rfl⟩
    exact ⟨_, ⟨x, l, blk_win h1 h2 h3, rfl⟩, wd_lab _ _ _⟩
  · rintro ⟨_, ⟨x, l, h, rfl⟩, rfl⟩
    exact ⟨x, l, win_blk h, h.1, h.2.1, (wd_lab _ _ _).symm⟩

theorem bw_finite (hD : Scaled D) (q : ℕ) : (BW D q).Finite := by
  rw [bw_eq]; exact (windows_len hD q 1).1.image _

theorem bw_card (hD : Scaled D) (q : ℕ) : (BW D q).ncard ≤ (Wset D q 1).ncard := by
  rw [bw_eq]; exact Set.ncard_image_le (windows_len hD q 1).1

/-- a word made of at most `k` words of `S` -/
def Made (S : Set (List α)) (k : ℕ) (w : List α) : Prop :=
  ∃ parts : List (List α), parts ≠ [] ∧ (∀ p ∈ parts, p ∈ S) ∧ parts.flatten = w ∧ parts.length ≤ k

theorem Made.mono {S S' : Set (List α)} {k k' : ℕ} {w : List α} (h : Made S k w) (hS : S ⊆ S')
    (hk : k ≤ k') : Made S' k' w := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  exact ⟨p, h1, fun x hx => hS (h2 x hx), h3, h4.trans hk⟩

theorem Made.append {S : Set (List α)} {k k' : ℕ} {w w' : List α} (h : Made S k w)
    (h' : Made S k' w') : Made S (k + k') (w ++ w') := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  obtain ⟨p', -, h2', h3', h4'⟩ := h'
  refine ⟨p ++ p', by simp [h1], fun x hx => ?_, by simp [h3, h3'], by simp; omega⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact h2 x hx
  · exact h2' x hx

theorem Made.one {S : Set (List α)} {w : List α} (h : w ∈ S) : Made S 1 w :=
  ⟨[w], by simp, by simpa using h, by simp, by simp⟩

/-- the parts of a sequence of blocks -/
theorem flat (q : ℕ) {p : ℤ} (h : Cut D q p) (k : ℕ) :
    ((List.range k).map fun i => wd D (pt D q p i) (len D q (pt D q p i))).flatten =
      wd D p (pt D q p k - p).toNat := by
  induction k with
  | zero => simp [pt, wd]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih]
    have h1 : p ≤ pt D q p k := (pt_mono h).monotone (Nat.zero_le k)
    have e : (pt D q p (k + 1) - p).toNat = (pt D q p k - p).toNat + len D q (pt D q p k) := by
      simp only [pt]; omega
    rw [e, wd_add]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [show p + ((pt D q p k - p).toNat : ℤ) = pt D q p k by omega]

theorem Win.made {q k : ℕ} {p : ℤ} {L : ℕ} (h : Win D q k p L) : Made (BW D q) k (wd D p L) := by
  have hc := h.2.2.2.1
  have hk : 0 < k := by have := h.2.2.2.2.2; omega
  refine ⟨_, ?_, ?_, (flat q hc k).trans (by rw [h.end_]; congr 1; omega), by simp⟩
  · simp; omega
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    have hi := List.mem_range.1 hi
    have m1 : p ≤ pt D q p i := (pt_mono hc).monotone (Nat.zero_le i)
    have m2 : pt D q p (i + 1) ≤ p + L := by rw [← h.end_]; exact (pt_mono hc).monotone hi
    simp only [pt] at m2
    have := h.1; have := h.2.1
    exact ⟨_, _, pt_blk hc i, by omega, by omega, rfl⟩

/-- the row of an interval between two cuts -/
theorem row {q : ℕ} {a b : ℤ} (ha : Cut D q a) (hb : Cut D q b) (hab : a < b) (h0 : 0 ≤ a)
    (hn : b ≤ D.n) : Made (BW D q) ((cuts D q a b).card + 1) (wd D a (b - a).toNat) := by
  have e : a + ((b - a).toNat : ℤ) = b := by omega
  exact Win.made ⟨h0, by omega, by omega, ha, by rw [e]; exact hb, by rw [e]⟩

theorem row_len (hD : Scaled D) {q : ℕ} {a b : ℤ} (ha : Cut D q a) (hb : Cut D q b) (hab : a < b)
    (h0 : 0 ≤ a) (hn : b ≤ D.n) {N : ℕ}
    (hN : 13 + 12 * ((b - a : ℤ) / ((3:ℝ) / 2) ^ (q / 2)) ≤ N) :
    Made (BW D q) N (wd D a (b - a).toNat) := by
  refine (row ha hb hab h0 hn).mono subset_rfl ?_
  have := density' hD q h0 hab.le hn
  have h2 : (((cuts D q a b).card + 1 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  exact_mod_cast h2

theorem wd_split {a b c : ℤ} (h : a ≤ b) (h' : b ≤ c) :
    wd D a (c - a).toNat = wd D a (b - a).toNat ++ wd D b (c - b).toNat := by
  rw [show (c - a).toNat = (b - a).toNat + (c - b).toNat by omega, wd_add,
    show a + ((b - a).toNat : ℤ) = b by omega]

/-- strings between two cuts of `[a, a+m]` -/
def Listed (D : Data α) (q : ℕ) (I : Finset ℕ) (m : ℕ) : Set (List α) :=
  {w | ∃ a ∈ I, ∃ c c' : ℤ, Cut D q c ∧ Cut D q c' ∧ c < c' ∧ (a:ℤ) ≤ c ∧ c' ≤ a + m ∧ c' ≤ D.n ∧
    wd D c (c' - c).toNat = w}

/-- Lemma 4.1: a short row -/
theorem short_row (hD : Scaled D) {T : List α} (hT : Text D T) {q m : ℕ} {I : Finset ℕ}
    (hI : ∀ p k, k ≤ m → p + k ≤ T.length →
      ∃ a ∈ I, ∃ i, i + k ≤ 2 * m ∧ a + i + k ≤ T.length ∧ sub T (a + i) k = sub T p k)
    {x : ℤ} {l : ℕ} (hl : 0 < l) (h0 : 0 ≤ x) (hn : x + l ≤ D.n) (hx : Cut D q x)
    (hy : Cut D q (x + l)) (hm : l ≤ m) :
    Made (BW D q ∪ Listed D q I (2 * m)) 400 (wd D x l) := by
  have hs : (1:ℝ) ≤ ((3:ℝ) / 2) ^ (q / 2) := one_le_pow₀ (by norm_num)
  set s := ((3:ℝ) / 2) ^ (q / 2) with hsd
  have hr := r_le hD q
  rw [← hsd] at hr
  set ρ : ℤ := (r D q : ℤ) with hρ
  have hrr : (ρ : ℝ) ≤ 10 * s := by rw [hρ]; exact_mod_cast hr
  have hTn := hT.1
  have ew : wd D x l = wd D x (x + l - x).toNat := by congr 1; omega
  -- the first cut from `x + ρ` on, and the last one before `x + l - ρ`
  have small : ∀ a b : ℤ, Cut D q a → Cut D q b → a < b → 0 ≤ a → b ≤ D.n →
      (∀ z ∈ cuts D q a b, z ≤ a + ρ ∨ b - ρ ≤ z) →
      Made (BW D q ∪ Listed D q I (2 * m)) 330 (wd D a (b - a).toNat) := by
    intro a b ha hb hab h0 hn hz
    refine (row ha hb hab h0 hn).mono Set.subset_union_left ?_
    have h1 : cuts D q a b ⊆ ccuts D q a (a + ρ) ∪ ccuts D q (b - ρ) b := by
      intro z h
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cuts.1 h
      rcases hz z h with h4 | h4
      · exact mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 (by omega), h3⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 (by omega), h3⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have c1 := ccuts_card hD q (a := a) (b := a + ρ) (by omega)
    have c2 := ccuts_card hD q (a := b - ρ) (b := b) (by omega)
    rw [← hsd] at c1 c2
    have e1 : ((a + ρ - a : ℤ) : ℝ) / s ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]; push_cast; linarith
    have e2 : ((b - (b - ρ) : ℤ) : ℝ) / s ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]; push_cast; linarith
    have h3 := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at h3
    have h4 : ((cuts D q a b).card : ℝ) ≤ ((268:ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_le.1 h4
    omega
  by_cases hmid : ∃ z ∈ cuts D q x (x + l), x + ρ < z ∧ z < x + l - ρ
  swap
  · push Not at hmid
    rw [ew]
    refine (small x (x + l) hx hy (by omega) h0 hn fun z hz => ?_).mono subset_rfl (by omega)
    by_contra hcon
    have := hmid z hz (by omega)
    omega
  let F := (cuts D q x (x + l)).filter fun z => x + ρ < z ∧ z < x + l - ρ
  have hF : F.Nonempty := by obtain ⟨z, h1, h2⟩ := hmid; exact ⟨z, mem_filter.2 ⟨h1, h2⟩⟩
  obtain ⟨m1, m2, m3⟩ := mem_filter.1 (F.min'_mem hF)
  obtain ⟨n1, n2, n3⟩ := mem_filter.1 (F.max'_mem hF)
  have mn : F.min' hF ≤ F.max' hF := F.min'_le _ (F.max'_mem hF)
  have mmin : ∀ z ∈ F, F.min' hF ≤ z := fun z hz => F.min'_le z hz
  have mmax : ∀ z ∈ F, z ≤ F.max' hF := fun z hz => F.le_max' z hz
  set c := F.min' hF
  set c' := F.max' hF
  obtain ⟨⟨p1, p2⟩, p3⟩ := mem_cuts.1 m1
  obtain ⟨⟨q1, q2⟩, q3⟩ := mem_cuts.1 n1
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  -- left and right margin
  have left : Made (BW D q ∪ Listed D q I (2 * m)) 135 (wd D x (c - x).toNat) := by
    refine (row hx p3 p1 h0 (by omega)).mono Set.subset_union_left ?_
    have h1 : cuts D q x c ⊆ ccuts D q x (x + ρ) := by
      intro z h
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cuts.1 h
      refine mem_filter.2 ⟨mem_Icc.2 ?_, h3⟩
      by_contra hcon
      have : z ∈ F := mem_filter.2 ⟨mem_cuts.2 ⟨⟨h1, by omega⟩, h3⟩, by omega, by omega⟩
      have := mmin z this; omega
    have c1 := ccuts_card hD q (a := x) (b := x + ρ) (by omega)
    rw [← hsd] at c1
    have e1 : ((x + ρ - x : ℤ) : ℝ) / s ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]; push_cast; linarith
    have h3 := (Nat.cast_le (α := ℝ)).2 (card_le_card h1)
    have h4 : ((cuts D q x c).card : ℝ) ≤ ((134:ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_le.1 h4
    omega
  have right : Made (BW D q ∪ Listed D q I (2 * m)) 135 (wd D c' (x + l - c').toNat) := by
    refine (row q3 hy q2 (by omega) (by omega)).mono Set.subset_union_left ?_
    have h1 : cuts D q c' (x + l) ⊆ ccuts D q (x + l - ρ) (x + l) := by
      intro z h
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cuts.1 h
      refine mem_filter.2 ⟨mem_Icc.2 ?_, h3⟩
      by_contra hcon
      have : z ∈ F := mem_filter.2 ⟨mem_cuts.2 ⟨⟨by omega, h2⟩, h3⟩, by omega, by omega⟩
      have := mmax z this; omega
    have c1 := ccuts_card hD q (a := x + l - ρ) (b := x + l) (by omega)
    rw [← hsd] at c1
    have e1 : ((x + l - (x + l - ρ) : ℤ) : ℝ) / s ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]; push_cast; linarith
    have h3 := (Nat.cast_le (α := ℝ)).2 (card_le_card h1)
    have h4 : ((cuts D q c' (x + l)).card : ℝ) ≤ ((134:ℕ) : ℝ) := by push_cast at h3 ⊢; linarith
    have := Nat.cast_le.1 h4
    omega
  rw [ew, wd_split (b := c) (by omega) (by omega)]
  rcases eq_or_lt_of_le mn with e | mn
  · rw [e] at left ⊢
    exact (left.append right).mono subset_rfl (by omega)
  · rw [wd_split (a := c) (b := c') (by omega) (by omega)]
    refine (left.append (Made.append (Made.one (Or.inr ?_)) right)).mono subset_rfl (by omega)
    obtain ⟨a, ha, i, i1, i2, i3⟩ := hI x.toNat l hm (by omega)
    rw [hT.sub (by omega), hT.sub (by omega)] at i3
    have ht : ∀ z, x ≤ z → z < x + l → D.t z = D.t (z + ((a + i : ℕ) - x)) := by
      intro z z1 z2
      have := congrArg (fun w => w[(z - x).toNat]?) i3
      have hz : (z - x).toNat < l := by omega
      simp only [List.getElem?_map, List.getElem?_range hz, Option.map_some, Option.some.injEq] at this
      rw [show ((x.toNat : ℤ)) + ((z - x).toNat : ℤ) = z by omega,
        show ((a + i : ℕ) : ℤ) + ((z - x).toNat : ℤ) = z + ((a + i : ℕ) - x) by omega] at this
      exact this.symm
    have g := local_ (D := D) (a := x) (b := x + l) (d := (a + i : ℕ) - x) h0 hn (by omega)
      (by omega) ht q
    rw [← hρ] at g
    refine ⟨a, ha, c + ((a + i : ℕ) - x), c' + ((a + i : ℕ) - x), ?_, ?_, by omega, by omega,
      by push_cast; omega, by omega, ?_⟩
    · unfold Cut at p3 ⊢; rw [← g.2 c (by omega) (by omega)]; exact p3
    · unfold Cut at q3 ⊢; rw [← g.2 c' (by omega) (by omega)]; exact q3
    · rw [show c' + ((a + i : ℕ) - x) - (c + ((a + i : ℕ) - x)) = c' - c by ring]
      refine wd_congr fun k hk => ?_
      rw [ht (c + k) (by omega) (by omega)]
      congr 1; ring

end Grammar.Parts
