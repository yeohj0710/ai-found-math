import Mathlib

/-! # Block partitions (Section 3.1) and their locality (Lemma 3.2)

`H q p - 1` is the last level, up to `q`, at which the position `p` is a cut. Level `2j` is `P_j`
and level `2j+1` is `I_j`. The label of a block is the word of the pairs (letter, height) in it. -/

open Classical

namespace Grammar.Parts

variable {α : Type}

/-- `u` activity bounds, `ρ` orders of the labels, `n` length of the text `t` -/
structure Data (α : Type) where
  t : ℤ → α
  n : ℕ
  u : ℕ → ℕ
  ρ : ℕ → List (α × ℕ) → ℕ

variable (D : Data α)

/-- the label of `[x, x+l)` for the heights `h` -/
def lab (h : ℤ → ℕ) (x : ℤ) (l : ℕ) : List (α × ℕ) :=
  (List.range l).map fun i : ℕ => (D.t (x + i), h (x + i))

/-- `[x, x+l)` is a block at level `q` -/
def Blk (h : ℤ → ℕ) (q : ℕ) (x : ℤ) (l : ℕ) : Prop :=
  0 < l ∧ h x = q + 1 ∧ h (x + l) = q + 1 ∧ ∀ i : ℕ, 0 < i → i < l → h (x + i) ≠ q + 1

/-- an active block -/
def Act (h : ℤ → ℕ) (q : ℕ) (x : ℤ) (l : ℕ) : Prop :=
  Blk h q x l ∧ l ≤ D.u (q / 2) ∧ 0 ≤ x ∧ x + l ≤ D.n

/-- the run pass removes the cut `p` -/
def RemRun (h : ℤ → ℕ) (q : ℕ) (p : ℤ) : Prop :=
  ∃ l l' : ℕ, Act D h q (p - l) l ∧ Act D h q p l' ∧ lab D h (p - l) l = lab D h p l'

/-- the group pass removes the cut `p` -/
def RemGrp (h : ℤ → ℕ) (q : ℕ) (p : ℤ) : Prop :=
  ∃ l l' : ℕ, Act D h q (p - l) l ∧ Act D h q p l' ∧
    ¬ ∃ l'' : ℕ, Act D h q (p + l') l'' ∧
      D.ρ (q / 2) (lab D h p l') < D.ρ (q / 2) (lab D h (p - l) l) ∧
      D.ρ (q / 2) (lab D h p l') < D.ρ (q / 2) (lab D h (p + l') l'')

def Rem (h : ℤ → ℕ) (q : ℕ) (p : ℤ) : Prop :=
  if q % 2 = 0 then RemRun D h q p else RemGrp D h q p

noncomputable def H : ℕ → ℤ → ℕ
  | 0 => fun _ => 1
  | q + 1 => fun p => if H q p = q + 1 ∧ ¬ Rem D (H q) q p then q + 2 else H q p

def Cut (q : ℕ) (p : ℤ) : Prop := H D q p = q + 1

variable {D}

theorem H_succ (q : ℕ) (p : ℤ) :
    H D (q + 1) p = if H D q p = q + 1 ∧ ¬ Rem D (H D q) q p then q + 2 else H D q p := rfl

theorem H_le (q : ℕ) (p : ℤ) : H D q p ≤ q + 1 := by
  induction q with
  | zero => simp [H]
  | succ q ih => rw [H_succ]; split_ifs <;> omega

theorem cut_succ {q : ℕ} {p : ℤ} : Cut D (q + 1) p ↔ Cut D q p ∧ ¬ Rem D (H D q) q p := by
  unfold Cut
  rw [H_succ]
  have := H_le (D := D) q p
  split_ifs with h
  · simp [h.1, h.2]
  · constructor
    · intro h'; omega
    · intro h'; exact absurd h' h

theorem Cut.of_succ {q : ℕ} {p : ℤ} (h : Cut D (q + 1) p) : Cut D q p := (cut_succ.1 h).1

theorem Cut.down {q q' : ℕ} {p : ℤ} (h : Cut D q p) (hq : q' ≤ q) : Cut D q' p := by
  induction q with
  | zero => obtain rfl : q' = 0 := by omega
            exact h
  | succ q ih =>
    rcases Nat.lt_or_ge q q' with h1 | h1
    · obtain rfl : q' = q + 1 := by omega
      exact h
    · exact ih h.of_succ h1

theorem H_low {q q' : ℕ} (hq : q' ≤ q) (p : ℤ) : H D q' p = min (H D q p) (q' + 1) := by
  induction q with
  | zero => obtain rfl : q' = 0 := by omega
            simp [H]
  | succ q ih =>
    rcases Nat.lt_or_ge q q' with h1 | h1
    · obtain rfl : q' = q + 1 := by omega
      have := H_le (D := D) (q + 1) p; omega
    · rw [ih h1, H_succ]
      split_ifs with h
      · rw [h.1]; omega
      · rfl

theorem cut_zero (p : ℤ) : Cut D 0 p := by simp [Cut, H]

theorem cut_out {p : ℤ} (hp : p ≤ 0 ∨ (D.n : ℤ) ≤ p) (q : ℕ) : Cut D q p := by
  induction q with
  | zero => exact cut_zero p
  | succ q ih =>
    refine cut_succ.2 ⟨ih, fun h => ?_⟩
    have key : ∃ l l' : ℕ, Act D (H D q) q (p - l) l ∧ Act D (H D q) q p l' := by
      unfold Rem at h
      split_ifs at h
      · obtain ⟨l, l', h1, h2, -⟩ := h; exact ⟨l, l', h1, h2⟩
      · obtain ⟨l, l', h1, h2, -⟩ := h; exact ⟨l, l', h1, h2⟩
    obtain ⟨l, l', h1, h2⟩ := key
    have a1 := h1.1.1
    have a2 := h2.1.1
    have a3 := h1.2.2.1
    have a4 := h2.2.2.2
    omega

theorem exists_blk {q : ℕ} {p : ℤ} (h : Cut D q p) : ∃ l, Blk (H D q) q p l := by
  have ex : ∃ l : ℕ, 0 < l ∧ Cut D q (p + l) :=
    ⟨(max (D.n - p) 1).toNat, by omega, cut_out (Or.inr (by omega)) q⟩
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, h, (Nat.find_spec ex).2, fun i h1 h2 h3 => ?_⟩
  exact Nat.find_min ex h2 ⟨h1, h3⟩

theorem Blk.unique {h : ℤ → ℕ} {q : ℕ} {x : ℤ} {l l' : ℕ} (a : Blk h q x l) (b : Blk h q x l') :
    l = l' := by
  rcases lt_trichotomy l l' with h1 | h1 | h1
  · exact absurd a.2.2.1 (b.2.2.2 l a.1 h1)
  · exact h1
  · exact absurd b.2.2.1 (a.2.2.2 l' b.1 h1)

theorem Blk.unique_left {h : ℤ → ℕ} {q : ℕ} {p : ℤ} {l l' : ℕ} (a : Blk h q (p - l) l)
    (b : Blk h q (p - l') l') : l = l' := by
  rcases lt_trichotomy l l' with h1 | h1 | h1
  · have := b.2.2.2 (l' - l) (by omega) (by have := a.1; omega)
    rw [show p - (l':ℤ) + ((l' - l : ℕ) : ℤ) = p - l by omega] at this
    exact absurd a.2.1 this
  · exact h1
  · have := a.2.2.2 (l - l') (by omega) (by have := b.1; omega)
    rw [show p - (l:ℤ) + ((l - l' : ℕ) : ℤ) = p - l' by omega] at this
    exact absurd b.2.1 this

/-- every position lies in a block -/
theorem exists_blk_mem (q : ℕ) (p : ℤ) : ∃ (x : ℤ) (l : ℕ), Blk (H D q) q x l ∧ x ≤ p ∧ p < x + l := by
  have ex : ∃ i : ℕ, Cut D q (p - i) := ⟨p.toNat, cut_out (Or.inl (by omega)) q⟩
  obtain ⟨l, hl⟩ := exists_blk (Nat.find_spec ex)
  refine ⟨_, l, hl, by omega, ?_⟩
  by_contra hcon
  have h1 := hl.1
  have := Nat.find_min ex (m := Nat.find ex - l) (by omega)
  apply this
  rw [show p - ((Nat.find ex - l : ℕ) : ℤ) = p - (Nat.find ex : ℤ) + l by omega]
  exact hl.2.2.1

/-! ## Locality -/

/-- the margin at level `q` -/
def r (D : Data α) : ℕ → ℕ
  | 0 => 0
  | q + 1 => r D q + 2 * D.u (q / 2)

/-- the heights `h` and the letters agree on `[a, b]` after a shift by `d` -/
def Agree (D : Data α) (h : ℤ → ℕ) (a b d : ℤ) : Prop :=
  (∀ x, a ≤ x → x < b → D.t x = D.t (x + d)) ∧ ∀ x, a ≤ x → x ≤ b → h x = h (x + d)

theorem Agree.symm {h : ℤ → ℕ} {a b d : ℤ} (g : Agree D h a b d) : Agree D h (a + d) (b + d) (-d) :=
  ⟨fun x h1 h2 => by have := g.1 (x + -d) (by omega) (by omega); rw [this]; congr 1; omega,
   fun x h1 h2 => by have := g.2 (x + -d) (by omega) (by omega); rw [this]; congr 1; omega⟩

theorem Agree.lab {h : ℤ → ℕ} {a b d : ℤ} (g : Agree D h a b d) {x : ℤ} {l : ℕ} (h1 : a ≤ x)
    (h2 : x + l ≤ b) : lab D h x l = lab D h (x + d) l := by
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  rw [g.1 (x + i) (by omega) (by omega), g.2 (x + i) (by omega) (by omega)]
  simp only [show x + (i:ℤ) + d = x + d + i by ring]

theorem Agree.blk {h : ℤ → ℕ} {q : ℕ} {a b d : ℤ} (g : Agree D h a b d) {x : ℤ} {l : ℕ} (h1 : a ≤ x)
    (h2 : x + l ≤ b) (hb : Blk h q x l) : Blk h q (x + d) l := by
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine ⟨b1, by rw [← g.2 x h1 (by omega)]; exact b2, ?_, fun i i1 i2 => ?_⟩
  · rw [show x + d + (l:ℤ) = x + l + d by ring, ← g.2 (x + l) (by omega) h2]; exact b3
  · rw [show x + d + (i:ℤ) = x + i + d by ring, ← g.2 (x + i) (by omega) (by omega)]; exact b4 i i1 i2

theorem Agree.act {h : ℤ → ℕ} {q : ℕ} {a b d : ℤ} (g : Agree D h a b d) (ha : 0 ≤ a + d)
    (hb : b + d ≤ D.n) {x : ℤ} {l : ℕ} (h1 : a ≤ x) (h2 : x + l ≤ b) (hA : Act D h q x l) :
    Act D h q (x + d) l :=
  ⟨g.blk h1 h2 hA.1, hA.2.1, by omega, by omega⟩

/-- the decision at a cut is the same if there is room for two active blocks on both sides -/
theorem Agree.rem {h : ℤ → ℕ} {q : ℕ} {a b d : ℤ} (g : Agree D h a b d) (h0 : 0 ≤ a) (hn : b ≤ D.n)
    (h0' : 0 ≤ a + d) (hn' : b + d ≤ D.n) {p : ℤ} (h1 : a + 2 * D.u (q / 2) ≤ p)
    (h2 : p + 2 * D.u (q / 2) ≤ b) (hr : Rem D h q p) : Rem D h q (p + d) := by
  unfold Rem at hr ⊢
  split_ifs at hr ⊢ with hq
  · obtain ⟨l, l', a1, a2, a3⟩ := hr
    have e1 := a1.2.1
    have e2 := a2.2.1
    refine ⟨l, l', ?_, g.act h0' hn' (by omega) (by omega) a2, ?_⟩
    · have := g.act h0' hn' (by omega) (by omega) a1
      rwa [show p - (l:ℤ) + d = p + d - l by ring] at this
    · rw [show p + d - (l:ℤ) = p - l + d by ring, ← g.lab (by omega) (by omega),
        ← g.lab (by omega) (by omega)]
      exact a3
  · obtain ⟨l, l', a1, a2, a3⟩ := hr
    have e1 := a1.2.1
    have e2 := a2.2.1
    refine ⟨l, l', ?_, g.act h0' hn' (by omega) (by omega) a2, ?_⟩
    · have := g.act h0' hn' (by omega) (by omega) a1
      rwa [show p - (l:ℤ) + d = p + d - l by ring] at this
    · rintro ⟨l'', c1, c2, c3⟩
      have e3 := c1.2.1
      apply a3
      have c1' := g.symm.act (x := p + d + l') (l := l'') (by omega) (by omega) (by omega) (by omega) c1
      rw [show p + d + (l':ℤ) + -d = p + l' by ring] at c1'
      refine ⟨l'', c1', ?_, ?_⟩
      · rwa [show p + d - (l:ℤ) = p - l + d by ring, ← g.lab (by omega) (by omega),
          ← g.lab (by omega) (by omega)] at c2
      · rwa [show p + d + (l':ℤ) = p + l' + d by ring, ← g.lab (by omega) (by omega),
          ← g.lab (by omega) (by omega)] at c3

/-- Lemma 3.2: equal substrings `[a,b)` and `[a+d,b+d)` have equal heights up to the margin -/
theorem local_ {a b d : ℤ} (h0 : 0 ≤ a) (hn : b ≤ D.n) (h0' : 0 ≤ a + d) (hn' : b + d ≤ D.n)
    (ht : ∀ x, a ≤ x → x < b → D.t x = D.t (x + d)) (q : ℕ) :
    Agree D (H D q) (a + r D q) (b - r D q) d := by
  induction q with
  | zero => exact ⟨fun x h1 h2 => ht x (by simpa [r] using h1) (by simpa [r] using h2),
      fun x _ _ => by simp [H]⟩
  | succ q ih =>
    have er : (r D (q + 1) : ℤ) = r D q + 2 * D.u (q / 2) := by simp [r]
    refine ⟨fun x h1 h2 => ht x (by omega) (by omega), fun x h1 h2 => ?_⟩
    have hH := ih.2 x (by omega) (by omega)
    have hR : Rem D (H D q) q x ↔ Rem D (H D q) q (x + d) := by
      constructor
      · exact ih.rem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · intro h
        have := ih.symm.rem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
        rwa [show x + d + -d = x by ring] at this
    rw [H_succ, H_succ, ← hH]
    simp only [hR]

end Grammar.Parts
