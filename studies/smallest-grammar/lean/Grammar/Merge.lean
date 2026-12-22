import Grammar.Tables

/-! # The last merge of a long block -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

/-- there is a cut of level `q` strictly inside -/
def Inner (D : Data α) (q : ℕ) (x : ℤ) (l : ℕ) : Prop := ∃ z, x < z ∧ z < x + l ∧ Cut D q z

theorem not_inner {q : ℕ} {x : ℤ} {l : ℕ} (h : Blk (H D q) q x l) : ¬ Inner D q x l := by
  rintro ⟨z, h1, h2, h3⟩
  have := h.2.2.2 (z - x).toNat (by omega) (by omega)
  rw [show x + ((z - x).toNat : ℤ) = z by omega] at this
  exact this h3

theorem blk_of {q q' : ℕ} (hq : q ≤ q') {x : ℤ} {l : ℕ} (h : Blk (H D q') q' x l)
    (hi : ¬ Inner D q x l) : Blk (H D q) q x l :=
  ⟨h.1, Cut.down h.2.1 hq, Cut.down h.2.2.1 hq, fun i h1 h2 h3 => hi ⟨x + i, by omega, by omega, h3⟩⟩

theorem last_merge {q₁ q₂ : ℕ} {x : ℤ} {l : ℕ} (h : Blk (H D q₂) q₂ x l) (hq : q₁ ≤ q₂)
    (hi : Inner D q₁ x l) : ∃ q, q₁ ≤ q ∧ q < q₂ ∧ Inner D q x l ∧ Blk (H D (q + 1)) (q + 1) x l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  clear hq
  induction d generalizing q₁ with
  | zero => exact absurd hi (not_inner h)
  | succ d ih =>
    by_cases h1 : Inner D (q₁ + 1) x l
    · have h' : Blk (H D (q₁ + 1 + d)) (q₁ + 1 + d) x l := by
        rw [show q₁ + 1 + d = q₁ + (d + 1) by ring]; exact h
      obtain ⟨q, a1, a2, a3⟩ := ih h1 h'
      exact ⟨q, by omega, by omega, a3⟩
    · exact ⟨q₁, le_rfl, by omega, hi, blk_of (by omega) h h1⟩

theorem mk_win {q : ℕ} {x : ℤ} {l : ℕ} (h : Blk (H D (q + 1)) (q + 1) x l) (hi : Inner D q x l)
    (h0 : 0 ≤ x) (hn : x + l ≤ D.n) : ∃ k, 2 ≤ k ∧ Win D q k x l := by
  refine ⟨_, ?_, h0, hn, h.1, Cut.of_succ h.2.1, Cut.of_succ h.2.2.1, rfl⟩
  obtain ⟨z, h1, h2, h3⟩ := hi
  have : 0 < (cuts D q x (x + l)).card := card_pos.2 ⟨z, mem_cuts.2 ⟨⟨h1, h2⟩, h3⟩⟩
  omega

theorem rem_act {q : ℕ} {p : ℤ} (h : Rem D (H D q) q p) :
    ∃ l l' : ℕ, Act D (H D q) q (p - l) l ∧ Act D (H D q) q p l' := by
  unfold Rem at h
  split_ifs at h
  · obtain ⟨l, l', h1, h2, -⟩ := h; exact ⟨l, l', h1, h2⟩
  · obtain ⟨l, l', h1, h2, -⟩ := h; exact ⟨l, l', h1, h2⟩

/-- merged blocks are active -/
theorem act_all {q k : ℕ} {x : ℤ} {l : ℕ} (hb : Blk (H D (q + 1)) (q + 1) x l) (hw : Win D q k x l)
    (hk : 2 ≤ k) : ∀ i, i < k → Act D (H D q) q (pt D q x i) (len D q (pt D q x i)) := by
  have hx := hw.2.2.2.1
  have key : ∀ i, i + 1 < k → Act D (H D q) q (pt D q x i) (len D q (pt D q x i)) ∧
      Act D (H D q) q (pt D q x (i + 1)) (len D q (pt D q x (i + 1))) := by
    intro i hi
    have hm := (mem_cuts.1 (hw.pt_mem (show 0 < i + 1 by omega) hi)).1
    have h3 : ¬ Cut D (q + 1) (pt D q x (i + 1)) := by
      have := hb.2.2.2 (pt D q x (i + 1) - x).toNat (by omega) (by omega)
      rwa [show x + ((pt D q x (i + 1) - x).toNat : ℤ) = pt D q x (i + 1) by omega] at this
    have h4 : Rem D (H D q) q (pt D q x (i + 1)) := by
      by_contra h; exact h3 (cut_succ.2 ⟨pt_cut hx _, h⟩)
    obtain ⟨l1, l2, a1, a2⟩ := rem_act h4
    have e2 := a2.1.unique (pt_blk hx (i + 1))
    have e1 : l1 = len D q (pt D q x i) := by
      refine a1.1.unique_left (l' := len D q (pt D q x i)) ?_
      have : pt D q x (i + 1) - (len D q (pt D q x i) : ℤ) = pt D q x i := by simp [pt]
      rw [this]; exact pt_blk hx i
    have e3 : pt D q x (i + 1) - (l1 : ℤ) = pt D q x i := by rw [e1]; simp [pt]
    rw [e3] at a1
    subst e1 e2
    exact ⟨a1, a2⟩
  intro i hi
  by_cases h : i + 1 < k
  · exact (key i h).1
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact (key i hi).2

theorem merge_len {q k : ℕ} {x : ℤ} {l : ℕ} (hb : Blk (H D (q + 1)) (q + 1) x l)
    (hw : Win D q k x l) (hk : 2 ≤ k) : l ≤ k * D.u (q / 2) := by
  have key : ∀ i, i ≤ k → pt D q x i ≤ x + (i * D.u (q / 2) : ℕ) := by
    intro i
    induction i with
    | zero => intro _; simp [pt]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := (act_all hb hw hk i (by omega)).2.1
      simp only [pt]
      rw [Nat.succ_mul]
      push_cast at h1 ⊢
      omega
  have := key k le_rfl
  rw [hw.end_] at this
  omega

/-- the points of a run -/
theorem run_pt {q k : ℕ} (hq : q % 2 = 0) {x : ℤ} {l : ℕ} (hb : Blk (H D (q + 1)) (q + 1) x l)
    (hw : Win D q k x l) : ∀ i, i ≤ k → pt D q x i = x + (i * len D q x : ℕ) := by
  have hx := hw.2.2.2.1
  intro i
  induction i with
  | zero => intro _; simp [pt]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h3 : pt D q x i < x + l := by rw [← hw.end_]; exact (pt_mono hx) (by omega)
    have h5 : len D q (pt D q x i) = len D q x := by
      simpa [lb, lab, pt] using congrArg List.length (run_labels hq hb i h3)
    simp only [pt]; rw [h5, h1, Nat.succ_mul]; push_cast; ring

/-- a run is a power -/
theorem run_word {q k : ℕ} (hq : q % 2 = 0) {x : ℤ} {l : ℕ} (hb : Blk (H D (q + 1)) (q + 1) x l)
    (hw : Win D q k x l) : l = k * len D q x ∧ wd D x l = pw (wd D x (len D q x)) k := by
  have hx := hw.2.2.2.1
  have key : ∀ i, i ≤ k → pt D q x i = x + (i * len D q x : ℕ) ∧
      wd D x (i * len D q x) = pw (wd D x (len D q x)) i := by
    intro i
    induction i with
    | zero => intro _; simp [pt, wd, pw]
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 : pt D q x i < x + l := by rw [← hw.end_]; exact (pt_mono hx) (by omega)
      have h4 := run_labels hq hb i h3
      have h5 : len D q (pt D q x i) = len D q x := by
        simpa [lb, lab, pt] using congrArg List.length h4
      have h6 : wd D (pt D q x i) (len D q x) = wd D x (len D q x) := by
        have := congrArg (List.map Prod.fst) h4
        simp only [lb, wd_lab, h5, pt] at this
        exact this
      refine ⟨?_, ?_⟩
      · simp only [pt]; rw [h5, h1, Nat.succ_mul]; push_cast; ring
      · rw [Nat.succ_mul, wd_add, h2, ← h1, h6, pw_add, pw_one]
  obtain ⟨h1, h2⟩ := key k le_rfl
  rw [hw.end_] at h1
  have e : l = k * len D q x := by omega
  exact ⟨e, by rw [← h2, ← e]⟩

/-- the number of blocks of a merged block is bounded by density -/
theorem win_card (hD : Scaled D) {q k : ℕ} {x : ℤ} {l : ℕ} (hw : Win D q k x l) :
    (k : ℝ) ≤ 13 + 12 * (l / ((3:ℝ) / 2) ^ (q / 2)) := by
  have h1 := density' hD q hw.1 (show x ≤ x + l by omega) hw.2.1
  have h2 := hw.2.2.2.2.2
  have h3 : (k:ℝ) = (cuts D q x (x + l)).card + 1 := by exact_mod_cast h2.symm
  rw [show ((x + l - x : ℤ) : ℝ) = l by push_cast; ring] at h1
  linarith

/-- a cut inside a sequence is one of its points -/
theorem pt_of_cut {q : ℕ} {x z : ℤ} (hx : Cut D q x) (h : x ≤ z) (hz : Cut D q z) :
    ∃ i, z = pt D q x i := by
  have hbig : ∀ i : ℕ, x + i ≤ pt D q x i := by
    intro i
    induction i with
    | zero => simp [pt]
    | succ i ih => have := pt_lt hx i; push_cast; omega
  have ex : ∃ i, z < pt D q x i := ⟨(z - x).toNat + 1, by have := hbig ((z - x).toNat + 1); push_cast at this; omega⟩
  have h1 := Nat.find_spec ex
  obtain ⟨i, hi⟩ : ∃ i, Nat.find ex = i + 1 := by
    refine ⟨Nat.find ex - 1, ?_⟩
    have : Nat.find ex ≠ 0 := fun h0 => by rw [h0] at h1; simp only [pt] at h1; omega
    omega
  have h2 := Nat.find_min ex (m := i) (by omega)
  rw [hi] at h1
  refine ⟨i, ?_⟩
  by_contra hne
  have hb := pt_blk hx i
  simp only [pt] at h1
  have := hb.2.2.2 (z - pt D q x i).toNat (by omega) (by omega)
  rw [show pt D q x i + ((z - pt D q x i).toNat : ℤ) = z by omega] at this
  exact this hz

end Grammar.Parts
