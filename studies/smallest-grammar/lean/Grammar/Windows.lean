import Grammar.Density
import Grammar.Measures

/-! # Lemma 3.3: the number of distinct sequences of `k` consecutive labels

A sequence of blocks is given by its span `[p, p+L)`; the word `lab` of the span contains the
heights, hence also the cuts inside. -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

/-- `[p, p+L)` is a sequence of `k` consecutive blocks at level `q` -/
def Win (D : Data α) (q k : ℕ) (p : ℤ) (L : ℕ) : Prop :=
  0 ≤ p ∧ p + L ≤ D.n ∧ 0 < L ∧ Cut D q p ∧ Cut D q (p + L) ∧ (cuts D q p (p + L)).card + 1 = k

/-- the words of the sequences of `k` labels -/
def Wset (D : Data α) (q k : ℕ) : Set (List (α × ℕ)) :=
  {w | ∃ p L, Win D q k p L ∧ lab D (H D q) p L = w}

theorem cuts_ssub {q : ℕ} {a b b' : ℤ} (h : a < b) (h' : b < b') (hc : Cut D q b) :
    (cuts D q a b).card < (cuts D q a b').card := by
  refine card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ⟨b, mem_cuts.2 ⟨⟨h, h'⟩, hc⟩, ?_⟩)
  · obtain ⟨h1, h2⟩ := mem_cuts.1 hx
    exact mem_cuts.2 ⟨⟨h1.1, by omega⟩, h2⟩
  · intro hx; have := (mem_cuts.1 hx).1.2; omega

theorem cuts_ssub' {q : ℕ} {a a' b : ℤ} (h : a' < a) (h' : a < b) (hc : Cut D q a) :
    (cuts D q a b).card < (cuts D q a' b).card := by
  refine card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ⟨a, mem_cuts.2 ⟨⟨h, h'⟩, hc⟩, ?_⟩)
  · obtain ⟨h1, h2⟩ := mem_cuts.1 hx
    exact mem_cuts.2 ⟨⟨by omega, h1.2⟩, h2⟩
  · intro hx; have := (mem_cuts.1 hx).1.1; omega

theorem Win.unique {q k : ℕ} {p : ℤ} {L L' : ℕ} (a : Win D q k p L) (b : Win D q k p L') : L = L' := by
  obtain ⟨-, -, a3, -, a5, a6⟩ := a
  obtain ⟨-, -, b3, -, b5, b6⟩ := b
  rcases lt_trichotomy L L' with h | h | h
  · have := cuts_ssub (D := D) (a := p) (b' := p + L') (by omega) (by omega) a5; omega
  · exact h
  · have := cuts_ssub (D := D) (a := p) (b' := p + L) (by omega) (by omega) b5; omega

theorem Win.unique_end {q k : ℕ} {p p' : ℤ} {L L' : ℕ} (a : Win D q k p L) (b : Win D q k p' L')
    (e : p + L = p' + L') : p = p' ∧ L = L' := by
  obtain ⟨-, -, a3, a4, -, a6⟩ := a
  obtain ⟨-, -, b3, b4, -, b6⟩ := b
  rw [e] at a6
  rcases lt_trichotomy p p' with h | h | h
  · have := cuts_ssub' (D := D) (b := p' + L') h (by omega) b4; omega
  · exact ⟨h, by omega⟩
  · have := cuts_ssub' (D := D) (b := p' + L') h (by omega) a4; omega

/-- cuts of `[0,n]` in a closed interval -/
noncomputable def ccuts (D : Data α) (q : ℕ) (a b : ℤ) : Finset ℤ :=
  (Icc (max a 0) (min b D.n)).filter (Cut D q)

theorem ccuts_card (hD : Scaled D) (q : ℕ) {a b : ℤ} (hab : a ≤ b) :
    ((ccuts D q a b).card : ℝ) ≤ 14 + 12 * ((b - a : ℤ) / ((3:ℝ) / 2) ^ (q / 2)) := by
  have hx : (0:ℝ) ≤ (b - a : ℤ) / ((3:ℝ) / 2) ^ (q / 2) :=
    div_nonneg (by exact_mod_cast sub_nonneg.2 hab) (by positivity)
  by_cases h : max a 0 ≤ min b D.n
  · have h1 : ccuts D q a b ⊆ insert (max a 0) (insert (min b D.n) (cuts D q (max a 0) (min b D.n))) := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨h3, h4⟩ := mem_Icc.1 h1
      rcases eq_or_lt_of_le h3 with e | h3
      · exact mem_insert.2 (Or.inl e.symm)
      rcases eq_or_lt_of_le h4 with e | h4
      · exact mem_insert.2 (Or.inr (mem_insert.2 (Or.inl e)))
      exact mem_insert_of_mem (mem_insert_of_mem (mem_cuts.2 ⟨⟨h3, h4⟩, h2⟩))
    have h2 := (card_le_card h1).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_insert_le _ _) 1))
    have h3 := density' hD q (a := max a 0) (b := min b D.n) (by omega) h (by omega)
    have h4 : ((min b D.n - max a 0 : ℤ) : ℝ) / ((3:ℝ) / 2) ^ (q / 2) ≤
        (b - a : ℤ) / ((3:ℝ) / 2) ^ (q / 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (by omega : min b (D.n:ℤ) - max a 0 ≤ b - a)
    have h2' := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at h2'
    push_cast at h3 h4 ⊢
    linarith
  · have : ccuts D q a b = ∅ := by unfold ccuts; rw [Icc_eq_empty h, filter_empty]
    rw [this]; simp only [card_empty, Nat.cast_zero]; linarith

theorem Win.word_eq {q k : ℕ} {p : ℤ} {L : ℕ} (h : Win D q k p L) :
    ∀ L', Win D q k p L' → lab D (H D q) p L' = lab D (H D q) p L := fun L' h' => by
  rw [h.unique h']

/-- the sequences that start in `A` or end in `B` -/
theorem wset_card {q k : ℕ} (W : Set (List (α × ℕ))) (A B : Finset ℤ)
    (h : ∀ w ∈ W, ∃ p L, Win D q k p L ∧ lab D (H D q) p L = w ∧ (p ∈ A ∨ p + L ∈ B)) :
    W.Finite ∧ W.ncard ≤ A.card + B.card := by
  have hf : ∀ p : ℤ, ∃ w, ∀ L, Win D q k p L → lab D (H D q) p L = w := by
    intro p
    by_cases h : ∃ L, Win D q k p L
    · obtain ⟨L, hL⟩ := h; exact ⟨_, hL.word_eq⟩
    · exact ⟨[], fun L hL => absurd ⟨L, hL⟩ h⟩
  have hg : ∀ e : ℤ, ∃ w, ∀ p L, Win D q k p L → p + L = e → lab D (H D q) p L = w := by
    intro e
    by_cases h : ∃ p L, Win D q k p L ∧ p + L = e
    · obtain ⟨p, L, hL, he⟩ := h
      refine ⟨lab D (H D q) p L, fun p' L' h' he' => ?_⟩
      obtain ⟨rfl, rfl⟩ := hL.unique_end h' (by omega)
      rfl
    · exact ⟨[], fun p L hL he => absurd ⟨p, L, hL, he⟩ h⟩
  choose f hf using hf
  choose g hg using hg
  have sub : W ⊆ ↑(A.image f ∪ B.image g) := by
    intro w hw
    obtain ⟨p, L, h1, h2, h3 | h3⟩ := h w hw
    · exact mem_union_left _ (mem_image.2 ⟨p, h3, by rw [← hf p L h1, h2]⟩)
    · exact mem_union_right _ (mem_image.2 ⟨p + L, h3, by rw [← hg _ p L h1 rfl, h2]⟩)
  refine ⟨(finite_toSet _).subset sub, ?_⟩
  have := Set.ncard_le_ncard sub (finite_toSet _)
  rw [Set.ncard_coe_finset] at this
  exact this.trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

/-- the second bound of Lemma 3.3 -/
theorem windows_len (hD : Scaled D) (q k : ℕ) :
    (Wset D q k).Finite ∧
      ((Wset D q k).ncard : ℝ) ≤ 14 * (1 + D.n / ((3:ℝ) / 2) ^ (q / 2)) := by
  obtain ⟨h1, h2⟩ := wset_card (D := D) (q := q) (k := k) (Wset D q k) (ccuts D q 0 D.n) ∅ (by
    rintro w ⟨p, L, hw, e⟩
    refine ⟨p, L, hw, e, Or.inl (mem_filter.2 ⟨mem_Icc.2 ?_, hw.2.2.2.1⟩)⟩
    have := hw.1; have := hw.2.1; omega)
  refine ⟨h1, ?_⟩
  have h3 := ccuts_card hD q (a := 0) (b := D.n) (by omega)
  have h4 : ((Wset D q k).ncard : ℝ) ≤ (ccuts D q 0 D.n).card := by exact_mod_cast by simpa using h2
  have h5 : (0:ℝ) ≤ D.n / ((3:ℝ) / 2) ^ (q / 2) := by positivity
  push_cast at h3
  simp only [sub_zero] at h3
  linarith

/-- the text of `D` is the string `T` -/
def Text (D : Data α) (T : List α) : Prop :=
  D.n = T.length ∧ ∀ i : ℕ, i < T.length → T[i]? = some (D.t i)

theorem Text.sub {T : List α} (h : Text D T) {a k : ℕ} (hk : a + k ≤ T.length) :
    sub T a k = (List.range k).map fun i : ℕ => D.t ((a:ℤ) + i) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · rw [Grammar.sub, List.getElem?_take, List.getElem?_drop, if_pos hi, h.2 _ (by omega)]
    simp [hi]
  · rw [List.getElem?_eq_none (by rw [sub_length hk]; omega), List.getElem?_eq_none (by simpa using hi)]

theorem Text.attract {T : List α} (h : Text D T) {Γ : Finset ℕ} (hΓ : IsAttractor T Γ) {a : ℤ}
    {k : ℕ} (ha : 0 ≤ a) (hk : 0 < k) (hn : a + k ≤ D.n) :
    ∃ b : ℤ, 0 ≤ b ∧ b + k ≤ D.n ∧ (∀ i : ℕ, i < k → D.t (a + i) = D.t (b + i)) ∧
      ∃ g ∈ Γ, b ≤ (g:ℤ) ∧ (g:ℤ) < b + k := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  have hn' : a + k ≤ T.length := by have := h.1; omega
  have hl := sub_length (T := T) hn'
  obtain ⟨b, hb, g, hg, g1, g2⟩ := hΓ (Grammar.sub T a k)
    (List.length_pos_iff.1 (by omega)) (sub_infix T a k)
  rw [hl] at hb g2
  have hb' : b + k ≤ T.length := by
    have := congrArg List.length hb
    rw [hl, List.length_take, List.length_drop] at this
    omega
  refine ⟨b, by omega, by have := h.1; omega, fun i hi => ?_, g, hg, by omega, by omega⟩
  have e : Grammar.sub T b k = Grammar.sub T a k := hb
  rw [h.sub hn', h.sub hb'] at e
  have := congrArg (fun l => l[i]?) e
  simpa [hi] using this.symm

theorem r_le (hD : Scaled D) (q : ℕ) : (r D q : ℝ) ≤ 10 * ((3:ℝ) / 2) ^ (q / 2) := by
  have key : ∀ j, (r D (2 * j) : ℝ) ≤ 8 * ((3:ℝ) / 2) ^ j - 8 := by
    intro j
    induction j with
    | zero => simp [r]
    | succ j ih =>
      have e : (r D (2 * (j + 1)) : ℝ) = r D (2 * j) + 4 * D.u j := by
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
        simp only [r]
        rw [show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega]
        push_cast; ring
      have h1 : (D.u j : ℝ) ≤ ((3:ℝ) / 2) ^ j := by
        rw [hD j]; exact Nat.floor_le (by positivity)
      rw [e, pow_succ]; linarith
  obtain ⟨j, rfl | rfl⟩ : ∃ j, q = 2 * j ∨ q = 2 * j + 1 := ⟨q / 2, by omega⟩
  · have := key j
    rw [show 2 * j / 2 = j by omega]
    have : (0:ℝ) ≤ ((3:ℝ) / 2) ^ j := by positivity
    linarith [key j]
  · rw [show (2 * j + 1) / 2 = j by omega]
    have h1 : (D.u j : ℝ) ≤ ((3:ℝ) / 2) ^ j := by
      rw [hD j]; exact Nat.floor_le (by positivity)
    have e : (r D (2 * j + 1) : ℝ) = r D (2 * j) + 2 * D.u j := by
      simp only [r]; rw [show 2 * j / 2 = j by omega]; push_cast; ring
    rw [e]; linarith [key j]

/-- a sequence of blocks is found again at every occurrence of its extension by the margin -/
theorem Win.move {q k : ℕ} {p d : ℤ} {L : ℕ} (h : Win D q k p L) (h0 : 0 ≤ p - r D q)
    (hn : p + L + r D q ≤ D.n) (h0' : 0 ≤ p - r D q + d) (hn' : p + L + r D q + d ≤ D.n)
    (ht : ∀ x, p - r D q ≤ x → x < p + L + r D q → D.t x = D.t (x + d)) :
    Win D q k (p + d) L ∧ lab D (H D q) (p + d) L = lab D (H D q) p L := by
  have g := local_ (D := D) (a := p - r D q) (b := p + L + r D q) (d := d) h0 hn h0' hn' ht q
  rw [show p - (r D q : ℤ) + r D q = p by ring, show p + L + (r D q : ℤ) - r D q = p + L by ring] at g
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨⟨by omega, by omega, a3, ?_, ?_, ?_⟩, (g.lab le_rfl le_rfl).symm⟩
  · unfold Cut at a4 ⊢; rw [← g.2 p le_rfl (by omega)]; exact a4
  · unfold Cut at a5 ⊢
    rw [show p + d + (L:ℤ) = p + L + d by ring, ← g.2 (p + L) (by omega) le_rfl]; exact a5
  · rw [← a6]
    congr 1
    symm
    refine card_bij (fun x _ => x + d) (fun x hx => ?_) (fun x _ y _ e => by omega) (fun y hy => ?_)
    · obtain ⟨h1, h2⟩ := mem_cuts.1 hx
      refine mem_cuts.2 ⟨⟨by omega, by omega⟩, ?_⟩
      unfold Cut at h2 ⊢; rw [← g.2 x (by omega) (by omega)]; exact h2
    · obtain ⟨h1, h2⟩ := mem_cuts.1 hy
      refine ⟨y - d, mem_cuts.2 ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      unfold Cut at h2 ⊢
      rw [g.2 (y - d) (by omega) (by omega), show y - d + d = y by ring]; exact h2

/-- cuts from which at most `k` blocks start up to `g` -/
theorem back_card (q k : ℕ) (g : ℤ) :
    ((Icc 0 g).filter fun p => Cut D q p ∧ (cuts D q p (g + 1)).card < k).card ≤ k := by
  have := card_le_card_of_injOn (s := (Icc 0 g).filter fun p => Cut D q p ∧ (cuts D q p (g + 1)).card < k)
    (t := range k) (fun p => (cuts D q p (g + 1)).card)
    (fun p hp => mem_coe.2 (mem_range.2 (mem_filter.1 (mem_coe.1 hp)).2.2)) (by
      intro p hp p' hp' e
      obtain ⟨h1, h2, -⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨h1', h2', -⟩ := mem_filter.1 (mem_coe.1 hp')
      have b1 := (mem_Icc.1 h1).2
      have b2 := (mem_Icc.1 h1').2
      simp only at e
      rcases lt_trichotomy p p' with h | h | h
      · have := cuts_ssub' (D := D) (b := g + 1) h (by omega) h2'; omega
      · exact h
      · have := cuts_ssub' (D := D) (b := g + 1) h (by omega) h2; omega)
  simpa using this

/-- the first bound of Lemma 3.3 -/
theorem windows_gamma (hD : Scaled D) {T : List α} (hT : Text D T) (h0 : T ≠ []) (q k : ℕ) :
    ((Wset D q k).ncard : ℝ) ≤ 600 * ((k + 1) * gamma T) := by
  obtain ⟨Γ, hΓ, hc⟩ := gamma_spec T
  set m : ℤ := (r D q : ℤ) with hm
  let A : Finset ℤ := ccuts D q 0 m ∪ Γ.biUnion fun g => ccuts D q g (g + m) ∪
    (Icc 0 (g:ℤ)).filter fun p => Cut D q p ∧ (cuts D q p (g + 1)).card < k
  let B : Finset ℤ := ccuts D q (D.n - m) D.n ∪ Γ.biUnion fun g => ccuts D q (g - m) g
  have key := (wset_card (D := D) (q := q) (k := k) (Wset D q k) A B (by
    rintro w ⟨p, L, hw, e⟩
    have hw' := hw
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hw'
    by_cases c1 : p - m < 0
    · exact ⟨p, L, hw, e, Or.inl (mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 (by omega), a4⟩))⟩
    by_cases c2 : (D.n:ℤ) < p + L + m
    · exact ⟨p, L, hw, e, Or.inr (mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 (by omega), a5⟩))⟩
    obtain ⟨b, b1, b2, b3, g, hg, g1, g2⟩ := hT.attract hΓ (a := p - m) (k := L + 2 * r D q)
      (by omega) (by omega) (by push_cast; omega)
    push_cast at b2 g2
    obtain ⟨w1, w2⟩ := hw.move (d := b - (p - m)) (by omega) (by omega) (by omega) (by omega) (by
      intro x x1 x2
      have := b3 (x - (p - m)).toNat (by omega)
      rw [show p - m + ((x - (p - m)).toNat : ℤ) = x by omega,
        show b + ((x - (p - m)).toNat : ℤ) = x + (b - (p - m)) by omega] at this
      exact this)
    refine ⟨_, L, w1, w2.trans e, ?_⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := w1
    by_cases d1 : (g:ℤ) < p + (b - (p - m))
    · left
      refine mem_union_right _ (mem_biUnion.2 ⟨g, hg, mem_union_left _ (mem_filter.2 ⟨?_, c4⟩)⟩)
      exact mem_Icc.2 (by omega)
    by_cases d2 : p + (b - (p - m)) + L ≤ (g:ℤ)
    · right
      refine mem_union_right _ (mem_biUnion.2 ⟨g, hg, mem_filter.2 ⟨?_, c5⟩⟩)
      exact mem_Icc.2 (by omega)
    · left
      refine mem_union_right _ (mem_biUnion.2 ⟨g, hg, mem_union_right _
        (mem_filter.2 ⟨mem_Icc.2 (by omega), c4, ?_⟩)⟩)
      rw [← c6, Nat.lt_succ_iff]
      refine card_le_card fun x hx => ?_
      obtain ⟨h1, h2⟩ := mem_cuts.1 hx
      exact mem_cuts.2 ⟨⟨h1.1, by omega⟩, h2⟩)).2
  have hs : (0:ℝ) < ((3:ℝ) / 2) ^ (q / 2) := by positivity
  have hK : ∀ a b : ℤ, b - a = m → ((ccuts D q a b).card : ℝ) ≤ 134 := by
    intro a b hab
    have h1 := ccuts_card hD q (a := a) (b := b) (by omega)
    have h2 : ((b - a : ℤ) : ℝ) / ((3:ℝ) / 2) ^ (q / 2) ≤ 10 := by
      rw [hab, div_le_iff₀ hs, hm]; exact_mod_cast r_le hD q
    linarith
  have hA : (A.card : ℝ) ≤ 134 + Γ.card * (134 + k) := by
    have h1 : A.card ≤ (ccuts D q 0 m).card + ∑ g ∈ Γ, ((ccuts D q g (g + m)).card + k) := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
      exact sum_le_sum fun g _ => (card_union_le _ _).trans (Nat.add_le_add_left (back_card q k g) _)
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h2
    refine h2.trans (add_le_add (hK 0 m (by ring)) ?_)
    refine (sum_le_card_nsmul Γ _ (134 + (k:ℝ)) fun g _ => ?_).trans (by rw [nsmul_eq_mul])
    linarith [hK g (g + m) (by ring)]
  have hB : (B.card : ℝ) ≤ 134 + Γ.card * 134 := by
    have h1 : B.card ≤ (ccuts D q (D.n - m) D.n).card + ∑ g ∈ Γ, (ccuts D q (g - m) g).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h2
    refine h2.trans (add_le_add (hK _ _ (by ring)) ?_)
    refine (sum_le_card_nsmul Γ _ (134:ℝ) fun g _ => ?_).trans (by rw [nsmul_eq_mul])
    exact hK (g - m) g (by ring)
  have hG : (1:ℝ) ≤ gamma T := (one_delta h0).trans (delta_le_gamma T)
  have h3 : ((Wset D q k).ncard : ℝ) ≤ A.card + B.card := by exact_mod_cast key
  rw [hc] at hA hB
  have hk : (0:ℝ) ≤ k * gamma T := by positivity
  nlinarith

end Grammar.Parts
