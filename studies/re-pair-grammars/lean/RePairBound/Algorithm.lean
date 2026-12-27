import RePairBound.Scan

/-! Definition of Re-Pair, and why each history is a run in the model of cuts. -/

open Finset
set_option linter.all false
namespace RP
variable {α : Type*} [DecidableEq α]
/-- **Re-Pair.** `RePair s t T`: after `t` replacements the word `s` has become the row `T`. The symbol made in step `t` is `Sum.inr t`, so it is new.
In every step the chosen pair `x y` has the largest number of disjoint matches; ties are free. -/
inductive RePair (s : List α) : ℕ → List (α ⊕ ℕ) → Prop
  | start : RePair s 0 (s.map Sum.inl)
  | step {t : ℕ} {T : List (α ⊕ ℕ)} (x y : α ⊕ ℕ) : RePair s t T → 1 ≤ cnt x y T → (∀ u v, cnt u v T ≤ cnt x y T) → RePair s (t+1) (rep x y (Sum.inr t) T)
/-- the same with the whole history -/
structure Hist (s : List α) (R : ℕ) where
  T : ℕ → List (α ⊕ ℕ)
  x : ℕ → α ⊕ ℕ
  y : ℕ → α ⊕ ℕ
  T0 : T 0 = s.map Sum.inl
  st : ∀ t < R, T (t+1) = rep (x t) (y t) (Sum.inr t) (T t)
  p1 : ∀ t < R, 1 ≤ cnt (x t) (y t) (T t)
  mx : ∀ t < R, ∀ u v, cnt u v (T t) ≤ cnt (x t) (y t) (T t)
lemma Hist.ext {s : List α} {R : ℕ} (h : Hist s R) (x y : α ⊕ ℕ) (h1 : 1 ≤ cnt x y (h.T R)) (h2 : ∀ u v, cnt u v (h.T R) ≤ cnt x y (h.T R)) :
    ∃ h' : Hist s (R+1), (∀ t ≤ R, h'.T t = h.T t) ∧ h'.T (R+1) = rep x y (Sum.inr R) (h.T R) := by
  refine ⟨⟨fun t => if t ≤ R then h.T t else rep x y (Sum.inr R) (h.T R), fun t => if t < R then h.x t else x, fun t => if t < R then h.y t else y, by simp [h.T0], fun t ht => ?_, fun t ht => ?_, fun t ht u v => ?_⟩, fun t ht => by simp [ht], by simp⟩
  all_goals
    rcases (Nat.lt_succ_iff.1 ht).lt_or_eq with c | rfl
  · simp only [c, if_true, c.le, Nat.succ_le_of_lt c]; exact h.st t c
  · simp
  · simp only [c, if_true, c.le]; exact h.p1 t c
  · simpa using h1
  · simp only [c, if_true, c.le]; exact h.mx t c u v
  · simpa using h2 u v
lemma RePair.hist {s : List α} {t : ℕ} {T : List (α ⊕ ℕ)} (h : RePair s t T) : ∃ h : Hist s t, h.T t = T := by
  induction h with
  | start => exact ⟨⟨fun _ => s.map Sum.inl, fun t => Sum.inr t, fun t => Sum.inr t, rfl, fun t ht => absurd ht (Nat.not_lt_zero _), fun t ht => absurd ht (Nat.not_lt_zero _), fun t ht => absurd ht (Nat.not_lt_zero _)⟩, rfl⟩
  | step x y _ h1 h2 ih =>
    obtain ⟨h, rfl⟩ := ih
    obtain ⟨h', _, e⟩ := h.ext x y h1 h2; exact ⟨h', e⟩
lemma cnt_le {σ : Type*} [DecidableEq σ] (x y : σ) (T : List σ) : cnt x y T ≤ T.length := by have := rep_len (x := x) (y := y) (z := x) T; omega
lemma cnt_mem {σ : Type*} [DecidableEq σ] {x y : σ} (T : List σ) : 1 ≤ cnt x y T → x ∈ T ∧ y ∈ T := by
  fun_induction cnt x y T with
  | case1 => omega
  | case2 => omega
  | case3 a b t hh ih => intro _; obtain ⟨rfl, rfl⟩ := hh; simp
  | case4 a b t hh ih => intro h; have := ih h; exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
/-- every history can go on to a single token -/
lemma Hist.full {s : List α} : ∀ (m R : ℕ) (h : Hist s R), (h.T R).length ≤ m → ∃ R', R ≤ R' ∧ ∃ h' : Hist s R', h'.T R = h.T R ∧ (h'.T R').length ≤ 1 := by
  intro m
  induction m with
  | zero => intro R h hm; exact ⟨R, le_rfl, h, rfl, by omega⟩
  | succ m ih =>
    intro R h hm
    by_cases c : (h.T R).length ≤ 1
    · exact ⟨R, le_rfl, h, rfl, c⟩
    have : ∃ x y, 1 ≤ cnt x y (h.T R) := by
      match e : h.T R with
      | [] => rw [e] at c; simp at c
      | [a] => rw [e] at c; simp at c
      | a :: b :: t => exact ⟨a, b, by simp [cnt]⟩
    obtain ⟨x0, y0, h0⟩ := this
    classical
    obtain ⟨x, y, hxy⟩ := Nat.findGreatest_spec (P := fun m => ∃ x y, cnt x y (h.T R) = m) (cnt_le x0 y0 (h.T R)) ⟨x0, y0, rfl⟩
    have mx : ∀ u v, cnt u v (h.T R) ≤ cnt x y (h.T R) := fun u v => by
      rw [hxy]; exact Nat.le_findGreatest (P := fun m => ∃ x y, cnt x y (h.T R) = m) (cnt_le u v _) ⟨u, v, rfl⟩
    have h1 : 1 ≤ cnt x y (h.T R) := h0.trans (mx _ _)
    obtain ⟨h', e1, e2⟩ := h.ext x y h1 mx
    obtain ⟨R', r1, h'', e3, e4⟩ := ih (R+1) h' (by rw [e2]; have := rep_len (x := x) (y := y) (z := Sum.inr R) (h.T R); omega)
    -- the later history agrees with the earlier one
    obtain ⟨g, g1⟩ : ∃ g : Hist s R', ∀ t ≤ R, g.T t = h.T t ∧ g.T R' = h''.T R' := by
      refine ⟨⟨fun t => if t ≤ R then h'.T t else h''.T t, fun t => if t ≤ R then h'.x t else h''.x t, fun t => if t ≤ R then h'.y t else h''.y t, by simp [h'.T0], fun t ht => ?_, fun t ht => ?_, fun t ht u v => ?_⟩, fun t ht => ⟨by simp [ht, e1 t ht], by simp [show ¬ R' ≤ R by omega]⟩⟩
      · by_cases c1 : t < R
        · simp only [show t+1 ≤ R by omega, c1.le, if_true]; exact h'.st t (by omega)
        · by_cases c2 : t = R
          · subst c2; simp only [le_rfl, if_true, show ¬ t+1 ≤ t by omega, if_false]; rw [e3]; exact h'.st t (by omega)
          · simp only [show ¬ t+1 ≤ R by omega, show ¬ t ≤ R by omega, if_false]; exact h''.st t ht
      · by_cases c1 : t ≤ R
        · simp only [c1, if_true]; exact h'.p1 t (by omega)
        · simp only [c1, if_false]; exact h''.p1 t ht
      · by_cases c1 : t ≤ R
        · simp only [c1, if_true]; exact h'.mx t (by omega) u v
        · simp only [c1, if_false]; exact h''.mx t ht u v
    exact ⟨R', by omega, g, (g1 R le_rfl).1, by rw [(g1 R le_rfl).2]; exact e4⟩
/-! ### From the algorithm to the cuts -/
def E (x y : ℕ → α ⊕ ℕ) : ℕ → α ⊕ ℕ → List α
  | 0 => Sum.elim (fun a => [a]) (fun _ => [])
  | t+1 => fun z => if z = Sum.inr t then E x y t (x t) ++ E x y t (y t) else E x y t z
lemma E_inl (x y : ℕ → α ⊕ ℕ) (a : α) : ∀ t, E x y t (Sum.inl a) = [a] := by intro t; induction t with
  | zero => rfl
  | succ t ih => simp [E, ih]
lemma E_old (x y : ℕ → α ⊕ ℕ) {z : α ⊕ ℕ} {t : ℕ} (h : ∀ i, z = Sum.inr i → i < t) {r : ℕ} (hr : t ≤ r) : E x y r z = E x y t z := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have hn : z ≠ Sum.inr r := fun e => by have := h r e; omega
    simp only [E, if_neg hn]; exact ih
section
variable {s : List α} {R : ℕ} (h : Hist s R)
lemma Hist.old : ∀ t ≤ R, ∀ z ∈ h.T t, ∀ i, z = Sum.inr i → i < t := by
  intro t
  induction t with
  | zero => intro _ z hz i e; rw [h.T0, List.mem_map] at hz; obtain ⟨a, _, rfl⟩ := hz; cases e
  | succ t ih =>
    intro ht z hz i e
    rw [h.st t (by omega)] at hz
    rcases rep_mem _ z hz with c | c
    · rw [c] at e; have := Sum.inr.inj e; omega
    · have := ih (by omega) z c i e; omega
def Hist.e : α ⊕ ℕ → List α := E h.x h.y R
def Hist.l (z : α ⊕ ℕ) : ℤ := (h.e z).length
lemma Hist.e_new {t : ℕ} (ht : t < R) : h.e (Sum.inr t) = h.e (h.x t) ++ h.e (h.y t) := by
  obtain ⟨m1, m2⟩ := cnt_mem _ (h.p1 t ht)
  unfold Hist.e
  rw [E_old h.x h.y (t := t+1) (fun i hi => by have := Sum.inr.inj hi; omega) (by omega), E_old h.x h.y (h.old t ht.le _ m1) ht.le, E_old h.x h.y (h.old t ht.le _ m2) ht.le]
  simp only [E, if_true]
lemma Hist.l_new {t : ℕ} (ht : t < R) : h.l (Sum.inr t) = h.l (h.x t) + h.l (h.y t) := by unfold Hist.l; rw [h.e_new ht, List.length_append]; push_cast; ring
lemma Hist.pos : ∀ t ≤ R, ∀ z ∈ h.T t, 0 < h.l z := by
  intro t
  induction t with
  | zero => intro _ z hz; rw [h.T0, List.mem_map] at hz; obtain ⟨a, _, rfl⟩ := hz; unfold Hist.l Hist.e; rw [E_inl]; simp
  | succ t ih =>
    intro ht z hz
    obtain ⟨m1, m2⟩ := cnt_mem _ (h.p1 t (by omega))
    have a1 := ih (by omega) _ m1; have a2 := ih (by omega) _ m2
    rw [h.st t (by omega)] at hz
    rcases rep_mem _ z hz with c | c
    · rw [c, h.l_new (by omega)]; omega
    · exact ih (by omega) z c
lemma rep_flat {σ β : Type*} [DecidableEq σ] {x y z : σ} (e : σ → List β) (he : e z = e x ++ e y) (T : List σ) : (rep x y z T).flatMap e = T.flatMap e := by
  fun_induction rep x y z T with
  | case1 => rfl
  | case2 => rfl
  | case3 a b t hh ih => obtain ⟨rfl, rfl⟩ := hh; simp [List.flatMap_cons, ih, he]
  | case4 a b t hh ih => rw [List.flatMap_cons, ih, ← List.flatMap_cons]
lemma Hist.flat : ∀ t ≤ R, (h.T t).flatMap h.e = s := by
  intro t
  induction t with
  | zero => intro _; rw [h.T0]; unfold Hist.e; rw [List.flatMap_map]; simp [E_inl]
  | succ t ih => intro ht; rw [h.st t (by omega), rep_flat _ (h.e_new (by omega)), ih (by omega)]
/-- the input as a function on positions -/
def letterAt (s : List α) (i : ℤ) : Option α := s[i.toNat]?
lemma tok_word (T : List (α ⊕ ℕ)) : ∀ {a p q : ℤ} {z : α ⊕ ℕ}, 0 ≤ a → (∀ k : ℕ, k < (T.flatMap h.e).length → letterAt s (a+k) = (T.flatMap h.e)[k]?) → Tok h.l a T p q z → wd (letterAt s) p q = (h.e z).map some := by
  induction T with
  | nil => intro a p q z _ _ h; exact h.elim
  | cons c T ih =>
    intro a p q z h0 hw ht
    rw [List.flatMap_cons] at hw
    rcases ht with ⟨rfl, rfl, rfl⟩ | ht
    · unfold wd Hist.l
      refine List.ext_getElem (by simp) fun i i1 i2 => ?_
      simp only [List.getElem_ofFn, List.getElem_map]
      rw [List.length_map] at i2
      have := hw i (by rw [List.length_append]; omega)
      rw [this, List.getElem?_append_left i2, List.getElem?_eq_getElem i2]
    · refine ih (a := a + h.l c) (by unfold Hist.l; omega) (fun k hk => ?_) ht
      have := hw ((h.e c).length + k) (by rw [List.length_append]; omega)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at this
      rw [← this]; unfold Hist.l; congr 1; push_cast; ring
lemma Hist.word {t : ℕ} (ht : t ≤ R) {p q : ℤ} {z : α ⊕ ℕ} (hT : Tok h.l 0 (h.T t) p q z) : wd (letterAt s) p q = (h.e z).map some := by
  refine tok_word h _ le_rfl (fun k _ => ?_) hT
  rw [h.flat t ht, zero_add]; unfold letterAt; simp
lemma tok0 (u : List α) : ∀ {a p q : ℤ} {z : α ⊕ ℕ}, Tok h.l a (u.map Sum.inl) p q z ↔ ∃ k : ℕ, p = a+k ∧ q = p+1 ∧ ∃ c, u[k]? = some c ∧ z = Sum.inl c := by
  have l1 : ∀ c : α, h.l (Sum.inl c) = 1 := fun c => by unfold Hist.l Hist.e; rw [E_inl]; simp
  induction u with
  | nil => intro a p q z; simp [Tok]
  | cons b u ih =>
    intro a p q z
    rw [List.map_cons, Tok, ih, l1]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, c, h1, h2⟩)
      · exact ⟨0, by simp, rfl, b, by simp, rfl⟩
      · exact ⟨k+1, by push_cast; ring, rfl, c, by simpa using h1, h2⟩
    · rintro ⟨k, rfl, rfl, c, h1, h2⟩
      rcases k with _ | k
      · left; simp at h1; exact ⟨by simp, by simp, by rw [h2, h1]⟩
      · right; exact ⟨k, by push_cast; ring, rfl, c, by simpa using h1, h2⟩
lemma cu0 (u : List α) : ∀ a, cu h.l a (u.map Sum.inl) = Icc a (a+u.length) := by
  have l1 : ∀ c : α, h.l (Sum.inl c) = 1 := fun c => by unfold Hist.l Hist.e; rw [E_inl]; simp
  induction u with
  | nil => intro a; simp [cu]
  | cons b u ih => intro a; rw [List.map_cons, cu, ih, l1]; ext c; rw [mem_insert, mem_Icc, mem_Icc, List.length_cons]; push_cast; omega
/-- the cuts at time `t` -/
def Hist.C (t : ℕ) : Finset ℤ := cu h.l 0 (h.T t)
/-- two copies of a word whose outer cuts survive carry the same symbols -/
lemma Hist.same {n : ℤ} {r : ℕ} (hr : r ≤ R) (H : Run (letterAt s) n r) (hC : ∀ t, H.C t = h.C t) {a a' l : ℤ} (hl : 0 ≤ l) (raw : Same (letterAt s) a a' l) (a1 : a ∈ h.C r) (a2 : a+l ∈ h.C r) (b1 : a' ∈ h.C r) (b2 : a'+l ∈ h.C r) :
    ∀ t ≤ r, ∀ p q z, a ≤ p → q ≤ a+l → Tok h.l 0 (h.T t) p q z → Tok h.l 0 (h.T t) (a'+(p-a)) (a'+(q-a)) z := by
  have ag := H.replay le_rfl hl raw (by rwa [hC]) (by rwa [hC]) (by rwa [hC]) (by rwa [hC])
  have a0 := cu_ge (h.pos r hr) a1; have b0 := cu_ge (h.pos r hr) b1
  intro t
  induction t with
  | zero =>
    intro _ p q z p1 q1 hT
    rw [h.T0, tok0] at hT ⊢
    obtain ⟨k, k1, k2, c, k3, k4⟩ := hT
    refine ⟨(a'+(p-a)).toNat, by omega, by omega, c, ?_, k4⟩
    have := raw (p-a) (by omega) (by omega)
    unfold letterAt at this
    rw [show (a+(p-a)).toNat = k by omega, k3] at this; exact this.symm
  | succ t ih =>
    intro ht p q z p1 q1 hT
    have I := ih (by omega)
    have Ag1 := ag (t+1) ht
    rw [hC] at Ag1
    have P0 := h.pos t (by omega); have P1 := h.pos (t+1) (by omega)
    have A := tok_adj P1 hT
    have A' : Adj (h.C (t+1) : Set ℤ) (a'+(p-a)) (a'+(q-a)) := adj_tr Ag1 (d1 := p-a) (d2 := q-a) (by omega) (by omega) (by rw [show a+(p-a) = p by ring, show a+(q-a) = q by ring]; exact A)
    obtain ⟨z', hz'⟩ := adj_tok P1 A'
    have hz := h.l_new (show t < R by omega)
    have e := h.st t (by omega)
    have r1 := hT; have r2 := hz'
    rw [e] at r1 r2
    have zz : z' = z := by
      rcases rep_tok hz _ r1 with g | ⟨g, m, g1, g2⟩ <;> rcases rep_tok hz _ r2 with g' | ⟨g', m', g1', g2'⟩
      · exact tok_uniq P0 g' (I p q z p1 q1 g)
      · exfalso
        have t1 := tok_adj P0 (I p q z p1 q1 g); have t2 := tok_adj P0 g1'; have t3 := tok_adj P0 g2'
        have := t1.2.2.2 _ t2.2.1; have := t2.2.2.1; have := t3.2.2.1; omega
      · exfalso
        have s1 := (tok_ge P0 g1).2.1; have s2 := (tok_ge P0 g2).2.1
        have t1 := tok_adj P0 g'; have t2 := tok_adj P0 (I p m _ p1 (by omega) g1); have t3 := (tok_ge P0 (I m q _ (by omega) q1 g2)).2.1
        have := t1.2.2.2 _ t2.2.1; have := t2.2.2.1; omega
      · rw [g, g']
    rw [zz] at hz'; exact hz'
/-- a history is a run in the model of cuts -/
theorem Hist.run (hs : s ≠ []) : ∃ H : Run (letterAt s) (s.length) R, ∀ t, H.C t = h.C t := by
  classical
  have n1 : (1:ℤ) ≤ s.length := by exact_mod_cast List.length_pos_iff.2 hs
  have C0 : h.C 0 = Icc 0 (s.length:ℤ) := by unfold Hist.C; rw [h.T0, cu0, zero_add]
  obtain ⟨W, hW⟩ : ∃ W : α ⊕ ℕ → List (Option α), W = fun z => (h.e z).map some := ⟨_, rfl⟩
  have key : ∀ r ≤ R, (∀ t < r, Step (letterAt s) (h.C t) (h.C (t+1)) (W (h.x t)) (W (h.y t))) ∧
      (∀ t < r, ∀ u v (D : Finset ℤ), (∀ b ∈ D, Site (letterAt s) (h.C t) u v b) → (∀ a ∈ D, ∀ b ∈ D, ¬ Adj (h.C t) a b) → D.card ≤ (h.C t \ h.C (t+1)).card) ∧ ∀ t < r, 1 ≤ (h.C t \ h.C (t+1)).card := by
    intro r
    induction r with
    | zero => intro _; exact ⟨fun t ht => absurd ht (Nat.not_lt_zero _), fun t ht => absurd ht (Nat.not_lt_zero _), fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have hrR : r < R := by omega
      obtain ⟨H, hH⟩ : ∃ H : Run (letterAt s) (s.length) r, ∀ t, H.C t = h.C t := ⟨⟨h.C, fun t => W (h.x t), fun t => W (h.y t), n1, C0, i1, i2, i3⟩, fun t => rfl⟩
      have P0 := h.pos r (by omega)
      have hz := h.l_new hrR
      have m := cnt_mem _ (h.p1 r hrR)
      have hx : 0 < h.l (Sum.inr r) := by rw [hz]; have := P0 _ m.1; have := P0 _ m.2; omega
      have e : h.C (r+1) = cu h.l 0 (rep (h.x r) (h.y r) (Sum.inr r) (h.T r)) := by unfold Hist.C; rw [h.st r hrR]
      have crd : (h.C r \ h.C (r+1)).card = cnt (h.x r) (h.y r) (h.T r) := by rw [e]; exact rep_removed hz P0 hx 0
      -- equal words, equal symbols
      have inj : ∀ {p q p' q' : ℤ} {z z' : α ⊕ ℕ}, Tok h.l 0 (h.T r) p q z → Tok h.l 0 (h.T r) p' q' z' → wd (letterAt s) p q = wd (letterAt s) p' q' → z = z' := by
        intro p q p' q' z z' h1 h2 hw
        have a1 := tok_adj P0 h1; have a2 := tok_adj P0 h2
        have o1 := a1.2.2.1; have o2 := a2.2.2.1
        obtain ⟨g1, g2⟩ := (wd_eq o1.le o2.le).1 hw
        have := h.same (by omega) H hH (by omega) g2 a1.1 (by rw [show p+(q-p) = q by ring]; exact a1.2.1) a2.1 (by rw [show p'+(q-p) = q' by omega]; exact a2.2.1) r le_rfl p q z le_rfl (by omega) h1
        rw [sub_self, add_zero] at this
        exact tok_uniq P0 this h2
      have site : ∀ {X Y : α ⊕ ℕ} {b0 : ℤ}, (∃ p q, Tok h.l 0 (h.T r) p b0 X ∧ Tok h.l 0 (h.T r) b0 q Y) → ∀ b, Site (letterAt s) (h.C r) (W X) (W Y) b ↔ ∃ p q, Tok h.l 0 (h.T r) p b X ∧ Tok h.l 0 (h.T r) b q Y := by
        rintro X Y b0 ⟨p0, q0, t1, t2⟩ b
        constructor
        · rintro ⟨p, q, a1, a2, a3, a4⟩
          obtain ⟨z, hz1⟩ := adj_tok P0 a1; obtain ⟨z', hz2⟩ := adj_tok P0 a2
          have e1 := inj hz1 t1 (by rw [a3, h.word (by omega) t1, hW])
          have e2 := inj hz2 t2 (by rw [a4, h.word (by omega) t2, hW])
          rw [e1] at hz1; rw [e2] at hz2; exact ⟨p, q, hz1, hz2⟩
        · rintro ⟨p, q, a1, a2⟩
          exact ⟨p, q, tok_adj P0 a1, tok_adj P0 a2, by rw [h.word (by omega) a1, hW], by rw [h.word (by omega) a2, hW]⟩
      have S := rep_step hz (h.T r) P0 0
      rw [← e] at S
      have pos : 1 ≤ (h.C r \ h.C (r+1)).card := by rw [crd]; exact h.p1 r hrR
      obtain ⟨b0, hb0⟩ := card_pos.1 pos
      have s0 := ((S b0 (mem_sdiff.1 hb0).1).1 (mem_sdiff.1 hb0).2).1
      refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
      all_goals rcases (Nat.lt_succ_iff.1 ht).lt_or_eq with c | rfl
      · exact i1 t c
      · refine ⟨coe_subset.2 (by rw [e]; exact rep_cu hz _ 0), fun b hb => ?_⟩
        rw [mem_coe, S b (mem_coe.1 hb), site s0]
        refine and_congr_right fun _ => ⟨fun g a ha => ?_, fun g p c hc => g p (tok_adj P0 hc)⟩
        obtain ⟨z, hz⟩ := adj_tok P0 ha; exact g a z hz
      · exact i2 t c
      · intro u v D hD nd
        rw [crd]
        rcases D.eq_empty_or_nonempty with rfl | ⟨b1, hb1⟩
        · simp
        obtain ⟨p, q, a1, a2, a3, a4⟩ := hD b1 hb1
        obtain ⟨X, hX⟩ := adj_tok P0 a1; obtain ⟨Y, hY⟩ := adj_tok P0 a2
        have u1 : u = W X := by rw [← a3, h.word (by omega) hX, hW]
        have v1 : v = W Y := by rw [← a4, h.word (by omega) hY, hW]
        refine (?_ : D.card ≤ cnt X Y (h.T t)).trans (h.mx t hrR X Y)
        -- a symbol of the right length to use the lemma on scans
        have D' : ∀ b ∈ D, ∃ p q, Tok h.l 0 (h.T t) p b X ∧ Tok h.l 0 (h.T t) b q Y := fun b hb => (site ⟨p, q, hX, hY⟩ b).1 (by rw [← u1, ← v1]; exact hD b hb)
        exact cnt_max' P0 0 D D' nd
      · exact i3 t c
      · exact pos
  obtain ⟨k1, k2, k3⟩ := key R le_rfl
  exact ⟨⟨h.C, fun t => W (h.x t), fun t => W (h.y t), n1, C0, k1, k2, k3⟩, fun t => rfl⟩
end
end RP
