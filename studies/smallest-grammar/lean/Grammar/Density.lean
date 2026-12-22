import Grammar.Parts

/-! # Lemma 3.1: an interval of length `x` has `O(1 + x / s_j)` cuts -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

theorem left_blk {q : ℕ} {p : ℤ} (h : Cut D q p) : ∃ l : ℕ, Blk (H D q) q (p - l) l := by
  obtain ⟨x, l, hb, h1, h2⟩ := exists_blk_mem (D := D) q (p - 1)
  have : x + l = p := by
    by_contra hne
    have := hb.2.2.2 (p - x).toNat (by omega) (by omega)
    rw [show x + ((p - x).toNat : ℤ) = p by omega] at this
    exact this h
  exact ⟨l, by rwa [show p - (l:ℤ) = x by omega]⟩

theorem blk_low {q : ℕ} {p : ℤ} {l : ℕ} (h : Blk (H D q) q (p - l) l) (hp : 0 < p) : 0 ≤ p - l := by
  by_contra hcon
  have := h.2.2.2 (l - p).toNat (by omega) (by omega)
  rw [show p - (l:ℤ) + ((l - p).toNat : ℤ) = 0 by omega] at this
  exact this (cut_out (Or.inl le_rfl) q)

theorem blk_high {q : ℕ} {p : ℤ} {l : ℕ} (h : Blk (H D q) q p l) (hp : p < D.n) : p + l ≤ D.n := by
  by_contra hcon
  have := h.2.2.2 (D.n - p).toNat (by omega) (by omega)
  rw [show p + ((D.n - p).toNat : ℤ) = D.n by omega] at this
  exact this (cut_out (Or.inr le_rfl) q)

/-- cuts strictly inside an interval -/
noncomputable def cuts (D : Data α) (q : ℕ) (a b : ℤ) : Finset ℤ := (Ioo a b).filter (Cut D q)

theorem mem_cuts {q : ℕ} {a b p : ℤ} : p ∈ cuts D q a b ↔ (a < p ∧ p < b) ∧ Cut D q p := by
  simp [cuts]

theorem spaced (F : Finset ℤ) {a b : ℤ} (hab : a ≤ b) (hF : ∀ p ∈ F, a < p ∧ p < b) {L : ℕ}
    (hL : 0 < L) (h : ∀ p ∈ F, ∀ p' ∈ F, p < p' → p + L ≤ p') :
    (F.card : ℝ) ≤ 1 + (b - a : ℤ) / (L : ℝ) := by
  have hL' : (0:ℤ) < L := by exact_mod_cast hL
  have h1 : F.card ≤ (Icc (0:ℤ) ((b - a) / L)).card := by
    refine card_le_card_of_injOn (fun p => (p - a) / L) (fun p hp => ?_) ?_
    · have := hF p hp
      exact mem_coe.2 (mem_Icc.2 ⟨Int.ediv_nonneg (by omega) hL'.le,
        Int.ediv_le_ediv hL' (by omega)⟩)
    · have key : ∀ p ∈ F, ∀ p' ∈ F, p < p' → (p - a) / (L:ℤ) < (p' - a) / L := by
        intro p hp p' hp' hlt
        have := h p hp p' hp' hlt
        have e : (p - a) / (L:ℤ) + 1 = (p - a + L) / L := by
          rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hL'.ne']
        have : (p - a + L) / (L:ℤ) ≤ (p' - a) / L := Int.ediv_le_ediv hL' (by omega)
        omega
      intro p hp p' hp' he
      rcases lt_trichotomy p p' with h' | h' | h'
      · exact absurd he (key p hp p' hp' h').ne
      · exact h'
      · exact absurd he (key p' hp' p hp h').ne'
  have h0 : 0 ≤ (b - a) / (L:ℤ) := Int.ediv_nonneg (by omega) hL'.le
  have h2 : (F.card : ℤ) ≤ (b - a) / L + 1 := by
    have := h1
    rw [Int.card_Icc] at this
    omega
  have h3 : (((b - a) / (L:ℤ) : ℤ) : ℝ) ≤ (b - a : ℤ) / (L : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hL)]
    exact_mod_cast Int.ediv_mul_le (b - a) hL'.ne'
  have h4 : (F.card : ℝ) ≤ (((b - a) / (L:ℤ) : ℤ) : ℝ) + 1 := by exact_mod_cast h2
  linarith

/-- the cut before a strict local minimum with active neighbours -/
def LocMin (D : Data α) (q : ℕ) (p : ℤ) : Prop :=
  ∃ l l' l'' : ℕ, Act D (H D q) q (p - l) l ∧ Act D (H D q) q p l' ∧ Act D (H D q) q (p + l') l'' ∧
    D.ρ (q / 2) (lab D (H D q) p l') < D.ρ (q / 2) (lab D (H D q) (p - l) l) ∧
    D.ρ (q / 2) (lab D (H D q) p l') < D.ρ (q / 2) (lab D (H D q) (p + l') l'')

/-- a cut that survives the group pass is a local minimum or touches a long block -/
theorem survive {q : ℕ} (hq : q % 2 = 1) {p : ℤ} (h0 : 0 < p) (hn : p < D.n) (h : Cut D (q + 1) p) :
    LocMin D q p ∨ (∃ l : ℕ, Blk (H D q) q (p - l) l ∧ D.u (q / 2) < l) ∨
      ∃ l : ℕ, Blk (H D q) q p l ∧ D.u (q / 2) < l := by
  obtain ⟨hc, hr⟩ := cut_succ.1 h
  obtain ⟨l, hl⟩ := left_blk hc
  obtain ⟨l', hl'⟩ := exists_blk hc
  have b1 := blk_low hl h0
  have b2 := blk_high hl' hn
  have b3 := hl.1
  have b4 := hl'.1
  by_cases c1 : D.u (q / 2) < l
  · exact Or.inr (Or.inl ⟨l, hl, c1⟩)
  by_cases c2 : D.u (q / 2) < l'
  · exact Or.inr (Or.inr ⟨l', hl', c2⟩)
  left
  have A1 : Act D (H D q) q (p - l) l := ⟨hl, by omega, b1, by omega⟩
  have A2 : Act D (H D q) q p l' := ⟨hl', by omega, by omega, b2⟩
  rw [Rem, if_neg (by omega)] at hr
  by_contra hcon
  apply hr
  refine ⟨l, l', A1, A2, ?_⟩
  rintro ⟨l'', A3, e1, e2⟩
  exact hcon ⟨l, l', l'', A1, A2, A3, e1, e2⟩

theorem locmin_half (q : ℕ) (a b : ℤ) :
    2 * ((cuts D q a b).filter (LocMin D q)).card ≤ (cuts D q a b).card + 1 := by
  set N := cuts D q a b
  set M := N.filter (LocMin D q) with hM
  have hf : ∀ p : ℤ, ∃ l' : ℕ, LocMin D q p → Act D (H D q) q p l' := by
    intro p
    by_cases h : LocMin D q p
    · obtain ⟨l, l', l'', -, h2, -⟩ := h; exact ⟨l', fun _ => h2⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using hf
  have next : ∀ p ∈ M, ∀ p' ∈ M, p < p' → p + f p ≤ p' := by
    intro p hp p' hp' hlt
    have h1 := hf p (mem_filter.1 hp).2
    by_contra hcon
    have := h1.1.2.2.2 (p' - p).toNat (by omega) (by omega)
    rw [show p + ((p' - p).toNat : ℤ) = p' by omega] at this
    exact this (mem_cuts.1 (mem_filter.1 hp').1).2
  have notM : ∀ p ∈ M, p + f p ∉ M := by
    intro p hp hp'
    obtain ⟨l, l', l'', A1, A2, A3, e1, e2⟩ := (mem_filter.1 hp).2
    obtain ⟨k, k', k'', B1, B2, B3, g1, g2⟩ := (mem_filter.1 hp').2
    have h1 := hf p (mem_filter.1 hp).2
    obtain rfl : f p = l' := h1.1.unique A2.1
    obtain rfl : k = f p := B1.1.unique_left (by simpa using A2.1)
    obtain rfl : k' = l'' := B2.1.unique A3.1
    rw [show p + (f p : ℤ) - (f p : ℤ) = p by ring] at g1
    omega
  have far : (M.filter fun p => b ≤ p + f p).card ≤ 1 := by
    refine card_le_one.2 fun p hp p' hp' => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h1', h2'⟩ := mem_filter.1 hp'
    have b1 := (mem_cuts.1 (mem_filter.1 h1).1).1
    have b2 := (mem_cuts.1 (mem_filter.1 h1').1).1
    rcases lt_trichotomy p p' with h' | h' | h'
    · have := next p h1 p' h1' h'; omega
    · exact h'
    · have := next p' h1' p h1 h'; omega
  have near : (M.filter fun p => ¬ b ≤ p + f p).card ≤ (N \ M).card := by
    refine card_le_card_of_injOn (fun p => p + f p) (fun p hp => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hp)
      have h3 := hf p (mem_filter.1 h1).2
      have b1 := (mem_cuts.1 (mem_filter.1 h1).1).1
      have hh : p + (f p : ℤ) ∈ N \ M :=
        mem_sdiff.2 ⟨mem_cuts.2 ⟨⟨by omega, by omega⟩, h3.1.2.2.1⟩, notM p h1⟩
      exact hh
    · intro p hp p' hp' he
      have h1 := (mem_filter.1 (mem_coe.1 hp)).1
      have h1' := (mem_filter.1 (mem_coe.1 hp')).1
      have e1 := (hf p (mem_filter.1 h1).2).1.1
      have e2 := (hf p' (mem_filter.1 h1').2).1.1
      simp only at he
      rcases lt_trichotomy p p' with h' | h' | h'
      · have := next p h1 p' h1' h'; omega
      · exact h'
      · have := next p' h1' p h1 h'; omega
  have c1 := card_filter_add_card_filter_not (s := M) (fun p => b ≤ p + f p)
  have c2 := card_sdiff_add_card_eq_card (filter_subset (LocMin D q) N)
  rw [← hM] at c2
  omega

/-- cuts next to a long block are rare -/
theorem long_few (q : ℕ) {a b : ℤ} (hab : a ≤ b) :
    (((cuts D q a b).filter fun p => ∃ l : ℕ, Blk (H D q) q p l ∧ D.u (q / 2) < l).card : ℝ) ≤
      1 + (b - a : ℤ) / ((D.u (q / 2) + 1 : ℕ) : ℝ) := by
  refine spaced _ hab (fun p hp => (mem_cuts.1 (mem_filter.1 hp).1).1) (Nat.succ_pos _) ?_
  intro p hp p' hp' hlt
  obtain ⟨l, hl, hu⟩ := (mem_filter.1 hp).2
  by_contra hcon
  have := hl.2.2.2 (p' - p).toNat (by omega) (by omega)
  rw [show p + ((p' - p).toNat : ℤ) = p' by omega] at this
  exact this (mem_cuts.1 (mem_filter.1 hp').1).2

theorem long_few' (q : ℕ) {a b : ℤ} (hab : a ≤ b) :
    (((cuts D q a b).filter fun p => ∃ l : ℕ, Blk (H D q) q (p - l) l ∧ D.u (q / 2) < l).card : ℝ) ≤
      1 + (b - a : ℤ) / ((D.u (q / 2) + 1 : ℕ) : ℝ) := by
  refine spaced _ hab (fun p hp => (mem_cuts.1 (mem_filter.1 hp).1).1) (Nat.succ_pos _) ?_
  intro p' hp' p hp hlt
  obtain ⟨l, hl, hu⟩ := (mem_filter.1 hp).2
  by_contra hcon
  have := hl.2.2.2 (l - (p - p')).toNat (by omega) (by omega)
  rw [show p - (l:ℤ) + ((l - (p - p')).toNat : ℤ) = p' by omega] at this
  exact this (mem_cuts.1 (mem_filter.1 hp').1).2

/-- the scales of the paper -/
def Scaled (D : Data α) : Prop := ∀ j, D.u j = ⌊((3:ℝ) / 2) ^ j⌋₊

theorem group_step (hD : Scaled D) (j : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.n) :
    ((cuts D (2 * j + 2) a b).card : ℝ) ≤
      (cuts D (2 * j + 1) a b).card / 2 + 5 / 2 + 2 * ((b - a : ℤ) / ((3:ℝ) / 2) ^ j) := by
  set q := 2 * j + 1 with hq
  have hj : q / 2 = j := by omega
  have sub : cuts D (q + 1) a b ⊆ (cuts D q a b).filter (LocMin D q) ∪
      (((cuts D q a b).filter fun p => ∃ l : ℕ, Blk (H D q) q (p - l) l ∧ D.u (q / 2) < l) ∪
       ((cuts D q a b).filter fun p => ∃ l : ℕ, Blk (H D q) q p l ∧ D.u (q / 2) < l)) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cuts.1 hp
    have hN : p ∈ cuts D q a b := mem_cuts.2 ⟨⟨h1, h2⟩, h3.of_succ⟩
    rcases survive (by omega) (by omega) (by omega) h3 with h | h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hN, h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hN, h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hN, h⟩))
  have c1 := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_union_le _ _) _)
  have c2 := locmin_half (D := D) q a b
  have c3 := long_few (D := D) q hab
  have c4 := long_few' (D := D) q hab
  have e : ((b - a : ℤ) : ℝ) / ((D.u (q / 2) + 1 : ℕ) : ℝ) ≤ (b - a : ℤ) / ((3:ℝ) / 2) ^ j := by
    have h1 : ((3:ℝ) / 2) ^ j ≤ ((D.u (q / 2) + 1 : ℕ) : ℝ) := by
      rw [hj, hD j]; push_cast; exact (Nat.lt_floor_add_one _).le
    exact div_le_div_of_nonneg_left (by exact_mod_cast sub_nonneg.2 hab) (by positivity) h1
  have c1' := (Nat.cast_le (α := ℝ)).2 c1
  have c2' : 2 * (((cuts D q a b).filter (LocMin D q)).card : ℝ) ≤ (cuts D q a b).card + 1 := by
    exact_mod_cast c2
  push_cast at c1'
  show ((cuts D (q + 1) a b).card : ℝ) ≤ _
  linarith

theorem cuts_mono (q : ℕ) (a b : ℤ) : cuts D (q + 1) a b ⊆ cuts D q a b := fun p hp => by
  obtain ⟨h1, h2⟩ := mem_cuts.1 hp
  exact mem_cuts.2 ⟨h1, h2.of_succ⟩

/-- Lemma 3.1 -/
theorem density (hD : Scaled D) (j : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.n) :
    ((cuts D (2 * j) a b).card : ℝ) ≤ 12 * (1 + (b - a : ℤ) / ((3:ℝ) / 2) ^ j) := by
  have hx : (0:ℝ) ≤ (b - a : ℤ) := by exact_mod_cast sub_nonneg.2 hab
  induction j with
  | zero =>
    have h1 : ((cuts D (2 * 0) a b).card : ℤ) ≤ b - a := by
      have := card_filter_le (Ioo a b) (Cut D (2 * 0))
      rw [Int.card_Ioo] at this
      unfold cuts
      omega
    have h2 : ((cuts D (2 * 0) a b).card : ℝ) ≤ (b - a : ℤ) := by exact_mod_cast h1
    simp only [pow_zero, div_one]
    linarith
  | succ j ih =>
    have h1 := group_step hD j ha hab hb
    have h2 : ((cuts D (2 * j + 1) a b).card : ℝ) ≤ (cuts D (2 * j) a b).card := by
      exact_mod_cast card_le_card (cuts_mono (2 * j) a b)
    have h3 : ((b - a : ℤ) : ℝ) / ((3:ℝ) / 2) ^ (j + 1) = 2 / 3 * ((b - a : ℤ) / ((3:ℝ) / 2) ^ j) := by
      rw [pow_succ]; field_simp
    have h4 : (0:ℝ) ≤ (b - a : ℤ) / ((3:ℝ) / 2) ^ j := by positivity
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, h3]
    linarith

theorem density' (hD : Scaled D) (q : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.n) :
    ((cuts D q a b).card : ℝ) ≤ 12 * (1 + (b - a : ℤ) / ((3:ℝ) / 2) ^ (q / 2)) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, q = 2 * j ∨ q = 2 * j + 1 := ⟨q / 2, by omega⟩
  · rw [show 2 * j / 2 = j by omega]; exact density hD j ha hab hb
  · rw [show (2 * j + 1) / 2 = j by omega]
    refine le_trans ?_ (density hD j ha hab hb)
    exact_mod_cast card_le_card (cuts_mono (2 * j) a b)

end Grammar.Parts
