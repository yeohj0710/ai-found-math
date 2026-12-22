import Grammar.Windows

/-! # The blocks of a sequence, one after the other -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

/-- the length of the block that starts at the cut `p` -/
noncomputable def len (D : Data α) (q : ℕ) (p : ℤ) : ℕ :=
  if h : Cut D q p then (exists_blk h).choose else 0

theorem len_spec {q : ℕ} {p : ℤ} (h : Cut D q p) : Blk (H D q) q p (len D q p) := by
  rw [len, dif_pos h]; exact (exists_blk h).choose_spec

/-- the start of the `i`-th block after `p` -/
noncomputable def pt (D : Data α) (q : ℕ) (p : ℤ) : ℕ → ℤ
  | 0 => p
  | i + 1 => pt D q p i + len D q (pt D q p i)

/-- the `i`-th label after `p` -/
noncomputable def lb (D : Data α) (q : ℕ) (p : ℤ) (i : ℕ) : List (α × ℕ) :=
  lab D (H D q) (pt D q p i) (len D q (pt D q p i))

theorem pt_cut {q : ℕ} {p : ℤ} (h : Cut D q p) (i : ℕ) : Cut D q (pt D q p i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact (len_spec ih).2.2.1

theorem pt_lt {q : ℕ} {p : ℤ} (h : Cut D q p) (i : ℕ) : pt D q p i < pt D q p (i + 1) := by
  have := (len_spec (pt_cut h i)).1
  simp only [pt]; omega

theorem pt_mono {q : ℕ} {p : ℤ} (h : Cut D q p) : StrictMono (pt D q p) :=
  strictMono_nat_of_lt_succ (pt_lt h)

theorem pt_blk {q : ℕ} {p : ℤ} (h : Cut D q p) (i : ℕ) :
    Blk (H D q) q (pt D q p i) (len D q (pt D q p i)) := len_spec (pt_cut h i)

theorem pt_count {q : ℕ} {p : ℤ} (h : Cut D q p) (i : ℕ) :
    (cuts D q p (pt D q p (i + 1))).card = i := by
  induction i with
  | zero =>
    refine card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => ?_)
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cuts.1 hx
    have hb := len_spec h
    simp only [pt] at h2
    have := hb.2.2.2 (x - p).toNat (by omega) (by omega)
    rw [show p + ((x - p).toNat : ℤ) = x by omega] at this
    exact this h3
  | succ i ih =>
    have e : cuts D q p (pt D q p (i + 1 + 1)) =
        insert (pt D q p (i + 1)) (cuts D q p (pt D q p (i + 1))) := by
      ext x
      rw [mem_insert, mem_cuts, mem_cuts]
      have l1 := pt_lt h (i + 1)
      have l2 : p < pt D q p (i + 1) := (pt_mono h) (Nat.succ_pos i)
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases lt_trichotomy x (pt D q p (i + 1)) with h4 | h4 | h4
        · exact Or.inr ⟨⟨h1, h4⟩, h3⟩
        · exact Or.inl h4
        · exfalso
          have hb := pt_blk h (i + 1)
          have h2' : x < pt D q p (i + 1) + len D q (pt D q p (i + 1)) := h2
          have := hb.2.2.2 (x - pt D q p (i + 1)).toNat (by omega) (by omega)
          rw [show pt D q p (i + 1) + ((x - pt D q p (i + 1)).toNat : ℤ) = x by omega] at this
          exact this h3
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨l2, l1⟩, pt_cut h _⟩
        · exact ⟨⟨h1, by omega⟩, h3⟩
    rw [e, card_insert_of_notMem, ih]
    intro hx; have := (mem_cuts.1 hx).1.2; omega

theorem Win.end_ {q k : ℕ} {p : ℤ} {L : ℕ} (h : Win D q k p L) : pt D q p k = p + L := by
  obtain ⟨-, -, a3, a4, a5, a6⟩ := h
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have h1 := pt_count a4 k
  have l2 : p < pt D q p (k + 1) := (pt_mono a4) (Nat.succ_pos k)
  rcases lt_trichotomy (pt D q p (k + 1)) (p + L) with h | h | h
  · have := cuts_ssub (D := D) l2 h (pt_cut a4 _); omega
  · exact h
  · have := cuts_ssub (D := D) (a := p) (by omega) h a5; omega

/-- every interior cut of the span is one of the points -/
theorem Win.pt_mem {q k : ℕ} {p : ℤ} {L : ℕ} (h : Win D q k p L) {i : ℕ} (h0 : 0 < i) (hi : i < k) :
    pt D q p i ∈ cuts D q p (p + L) := by
  rw [← h.end_]
  exact mem_cuts.2 ⟨⟨(pt_mono h.2.2.2.1) h0, (pt_mono h.2.2.2.1) hi⟩, pt_cut h.2.2.2.1 i⟩

/-- equal words have equal blocks -/
theorem lab_agree {h : ℤ → ℕ} {p p' : ℤ} {L : ℕ} (e : lab D h p L = lab D h p' L)
    (e' : h (p + L) = h (p' + L)) : Agree D h p (p + L) (p' - p) := by
  have key : ∀ i : ℕ, i < L → D.t (p + i) = D.t (p' + i) ∧ h (p + i) = h (p' + i) := by
    intro i hi
    have := congrArg (fun l => l[i]?) e
    simpa [lab, hi] using this
  constructor
  · intro x h1 h2
    have := (key (x - p).toNat (by omega)).1
    rwa [show p + ((x - p).toNat : ℤ) = x by omega,
      show p' + ((x - p).toNat : ℤ) = x + (p' - p) by omega] at this
  · intro x h1 h2
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [e']; congr 1; ring
    · have := (key (x - p).toNat (by omega)).2
      rwa [show p + ((x - p).toNat : ℤ) = x by omega,
        show p' + ((x - p).toNat : ℤ) = x + (p' - p) by omega] at this

theorem Win.same {q k : ℕ} {p p' : ℤ} {L L' : ℕ} (h : Win D q k p L) (h' : Win D q k p' L')
    (e : lab D (H D q) p L = lab D (H D q) p' L') : ∀ i, i < k → lb D q p i = lb D q p' i := by
  have hl : L = L' := by simpa [lab] using congrArg List.length e
  subst hl
  have g := lab_agree e (by rw [show H D q (p + L) = q + 1 from h.2.2.2.2.1,
    show H D q (p' + L) = q + 1 from h'.2.2.2.2.1])
  have hp : ∀ i, i ≤ k → pt D q p' i = pt D q p i + (p' - p) := by
    intro i
    induction i with
    | zero => intro _; simp [pt]
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have b1 := pt_blk h.2.2.2.1 i
      have m1 : p ≤ pt D q p i := (pt_mono h.2.2.2.1).monotone (Nat.zero_le i)
      have m2 : pt D q p (i + 1) ≤ p + L := by
        rw [← h.end_]; exact (pt_mono h.2.2.2.1).monotone hi
      have b2 := g.blk m1 m2 b1
      rw [← ih] at b2
      have := b2.unique (pt_blk h'.2.2.2.1 i)
      simp only [pt]
      rw [← this, ih]; ring
  intro i hi
  have b1 := pt_blk h.2.2.2.1 i
  have m1 : p ≤ pt D q p i := (pt_mono h.2.2.2.1).monotone (Nat.zero_le i)
  have m2 : pt D q p (i + 1) ≤ p + L := by
    rw [← h.end_]; exact (pt_mono h.2.2.2.1).monotone hi
  have e1 := hp i (by omega)
  have b2 := g.blk m1 m2 b1
  rw [← e1] at b2
  unfold lb
  rw [g.lab m1 m2, ← e1, ← b2.unique (pt_blk h'.2.2.2.1 i)]

end Grammar.Parts
