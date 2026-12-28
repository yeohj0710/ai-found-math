import RePairBound.Uniform

/-! Lemma 1 of the paper on the exponent 1/3: how two copies of a word come apart. Sites that a step misses. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R : ℕ} {H : Run w n R}
/-- cuts that stay in step `t`, had at time `s` the pair type of the cuts removed in step `t`, and were not next to one of them -/
noncomputable def Mis (H : Run w n R) (s t : ℕ) : Finset ℤ := @Finset.filter ℤ (fun z => (∃ m ∈ H.C t \ H.C (t+1), ∃ x y, Site w (H.C s) x y m ∧ Site w (H.C s) x y z) ∧ ∀ m ∈ H.C t \ H.C (t+1), ¬ Adj (H.C s) z m ∧ ¬ Adj (H.C s) m z) (fun _ => Classical.propDecidable _) (H.C (t+1))
lemma mem_Mis {s t : ℕ} {z : ℤ} : z ∈ Mis H s t ↔ z ∈ H.C (t+1) ∧ (∃ m ∈ H.C t \ H.C (t+1), ∃ x y, Site w (H.C s) x y m ∧ Site w (H.C s) x y z) ∧ ∀ m ∈ H.C t \ H.C (t+1), ¬ Adj (H.C s) z m ∧ ¬ Adj (H.C s) m z := by
  unfold Mis; exact @Finset.mem_filter ℤ _ (fun _ => Classical.propDecidable _) _ _
lemma Site.uniq {S : Set ℤ} {x y x' y' : List α} {b : ℤ} (h : Site w S x y b) (h' : Site w S x' y' b) : x = x' ∧ y = y' := by
  obtain ⟨a, c, h1, h2, h3, h4⟩ := h; obtain ⟨a', c', h1', h2', h3', h4'⟩ := h'
  obtain rfl := h1.left h1'; obtain rfl := h2.right h2'
  exact ⟨h3.symm.trans h3', h4.symm.trans h4'⟩
theorem mis_card {s t : ℕ} (hst : s ≤ t) (ht : t < R) : (Mis H s t).card + 2 * H.f t ≤ 2 * H.f s := by
  obtain ⟨m, hm⟩ := card_pos.1 (H.pos t ht)
  have rs := H.anti hst ht.le
  have rr := H.anti (Nat.le_succ t) (by omega : t+1 ≤ R)
  obtain ⟨x, y, hS⟩ : ∃ x y, Site w (H.C s) x y m := by
    obtain ⟨a, c, h1, h2, _⟩ := H.removed ht hm
    have ms := rs (mem_sdiff.1 hm).1
    have := (H.sub ht.le (mem_coe.1 h1.1)).1; have := h1.2.2.1; have := (H.sub ht.le (mem_coe.1 h2.2.1)).2; have := h2.2.2.1
    obtain ⟨p, hp⟩ := H.pred (by omega) ms (by omega); obtain ⟨q, hq⟩ := H.succ (by omega) ms (by omega)
    exact ⟨_, _, p, q, hp, hq, rfl, rfl⟩
  have mem : ∀ z ∈ Mis H s t, z ∈ H.C (t+1) ∧ Site w (H.C s) x y z ∧ ∀ m ∈ H.C t \ H.C (t+1), ¬ Adj (H.C s) z m ∧ ¬ Adj (H.C s) m z := by
    intro z hz
    obtain ⟨h1, ⟨m', hm', x', y', h2, h3⟩, h4⟩ := mem_Mis.1 hz
    obtain ⟨rfl, rfl⟩ := (removed_type hst ht hm hm' hS).uniq h2
    exact ⟨h1, h3, h4⟩
  obtain ⟨D, d1, d2, d3⟩ := H.half (t := s) (Mis H s t) (fun b hb => rs (rr (mem b hb).1))
  have dis : Disjoint D (H.C t \ H.C (t+1)) := by
    rw [disjoint_left]; intro b h1 h2; exact (mem_sdiff.1 h2).2 (mem b (d1 h1)).1
  have := H.mx s (by omega) x y (D ∪ (H.C t \ H.C (t+1))) ?_ ?_
  · rw [card_union_of_disjoint dis] at this
    have e1 : H.f s = (H.C s \ H.C (s+1)).card := rfl
    have e2 : H.f t = (H.C t \ H.C (t+1)).card := rfl
    omega
  · intro b hb; rw [mem_union] at hb
    rcases hb with hb | hb
    · exact (mem b (d1 hb)).2.1
    · exact removed_type hst ht hm hb hS
  · intro a ha b hb hab
    rw [mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact d3 a ha b hb hab
    · exact ((mem a (d1 ha)).2.2 b hb).1 hab
    · exact ((mem b (d1 hb)).2.2 a ha).2 hab
    · exact H.nonadj ht a ha b hb (hab.of_sub (coe_subset.2 rs) (mem_sdiff.1 ha).1 (mem_sdiff.1 hb).1)
/-- all tokens between `u` and `v` have the word `X` -/
def UX (w : ℤ → α) (S : Set ℤ) (X : List α) (u v : ℤ) : Prop := u ∈ S ∧ v ∈ S ∧ u ≤ v ∧ ∀ c d, Adj S c d → u ≤ c → d ≤ v → wd w c d = X
/-- the status of the offset `y` differs in the two copies at time `t` -/
def Dif (H : Run w n R) (a a' : ℤ) (t : ℕ) (y : ℤ) : Prop := ¬ (a+y ∈ H.C t ↔ a'+y ∈ H.C t)
lemma wd_sub {S : Set ℤ} {a b : ℤ} (h : Adj S a b) {a' b' : ℤ} (h' : Adj S a' b') (e : wd w a b = wd w a' b') : b - a = b' - a' ∧ Same w a a' (b-a) := (wd_eq h.2.2.1.le h'.2.2.1.le).1 e
/-- a kept copy next to a removed cut lies between two equal tokens, and a neighbour differs -/
lemma near {s t : ℕ} (hst : s ≤ t) (ht : t < R) {a a' l y : ℤ} (raw : Same w a a' l) (ag : Ag (H.C s) (H.C s) a a' l) (a0 : a ∈ H.C s) (al : a+l ∈ H.C s) (y0 : 0 < y) (yl : y < l)
    (h1 : a+y ∈ H.C (t+1)) (h2 : a'+y ∈ H.C t \ H.C (t+1)) {m : ℤ} (hm : m ∈ H.C t \ H.C (t+1)) (hadj : Adj (H.C s) (a+y) m ∨ Adj (H.C s) m (a+y)) :
    ∃ Q, 0 < Q ∧ 0 ≤ y-Q ∧ y+Q ≤ l ∧ Adj (H.C s) (a'+y-Q) (a'+y) ∧ Adj (H.C s) (a'+y) (a'+y+Q) ∧ wd w (a'+y-Q) (a'+y) = wd w (a'+y) (a'+y+Q) ∧
      (Dif H a a' t (y+Q) ∨ Dif H a a' t (y-Q) ∨ Dif H a a' (t+1) (y-Q)) := by
  have rs := H.anti hst ht.le
  have rr := H.anti (Nat.le_succ t) (by omega : t+1 ≤ R)
  have a0' : a' ∈ H.C s := by have := (ag 0 le_rfl (by omega)).1 (by rwa [add_zero]); rwa [add_zero] at this
  have al' : a'+l ∈ H.C s := (ag l (by omega) le_rfl).1 al
  obtain ⟨g, g', k1, k2, k3, k4, k5, k6⟩ := H.removed ht hm
  obtain ⟨c, c', j1, j2, j3, j4, j5, j6⟩ := H.removed ht h2
  have o1 := k1.2.2.1; have o2 := k2.2.2.1; have o3 := j1.2.2.1; have o4 := j2.2.2.1
  obtain ⟨x1, x2⟩ := wd_sub k1 j1 (k3.trans j3.symm)
  obtain ⟨y1, y2⟩ := wd_sub k2 j2 (k4.trans j4.symm)
  have zt : a+y ∈ H.C t := rr h1
  -- a token at time `t` that is one token at time `s` elsewhere is one token at time `s`
  have one : ∀ {p q p' q' : ℤ}, Adj (H.C t) p q → Adj (H.C t) p' q' → wd w p q = wd w p' q' → Adj (H.C s) p q → Adj (H.C s) p' q' := by
    intro p q p' q' h1 h2 h3 h4
    have := h1.2.2.1; have := h2.2.2.1
    obtain ⟨e1, e2⟩ := wd_sub h1 h2 h3
    have ag := H.replay (T := t) ht.le (by omega) e2 (mem_coe.1 h1.1) (by rw [show p+(q-p) = q by ring]; exact h1.2.1) (mem_coe.1 h2.1) (by rw [show p'+(q-p) = q' by omega]; exact h2.2.1) s hst
    have := adj_tr ag (d1 := 0) (d2 := q-p) le_rfl le_rfl (by rw [add_zero, show p+(q-p) = q by ring]; exact h4)
    rwa [add_zero, show p'+(q-p) = q' by omega] at this
  have ms := rs (mem_sdiff.1 hm).1
  rcases hadj with hA | hA
  · -- the removed cut is on the right
    have lt := hA.2.2.1
    have gz : g = a+y := by
      have h3 := k1.2.2.2 _ (mem_coe.2 zt); have h4 := hA.2.2.2 _ (mem_coe.2 (rs (mem_coe.1 k1.1))); omega
    subst gz
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = m - (a+y) := ⟨_, rfl⟩
    have B1 := one k1 j1 (k3.trans j3.symm) hA
    have c1 : c = a'+y-Q := by omega
    rw [c1] at B1 j1 j3
    have ml : y + Q ≤ l := by have := hA.2.2.2 _ (mem_coe.2 al); omega
    have m0 : 0 ≤ y - Q := by have := B1.2.2.2 _ (mem_coe.2 a0'); omega
    have B2 : Adj (H.C s) (a'+y) (a'+y+Q) := by
      have := adj_tr ag (d1 := y) (d2 := y+Q) y0.le ml (by rw [show a+(y+Q) = m by omega]; exact hA)
      rwa [← add_assoc] at this
    have we : wd w (a'+y-Q) (a'+y) = wd w (a'+y) (a'+y+Q) := by
      rw [j3, ← k3, wd_eq (by omega) (by omega)]
      refine ⟨by omega, fun i i1 i2 => ?_⟩
      have := raw (y+i) (by omega) (by omega); rwa [← add_assoc, ← add_assoc] at this
    refine ⟨Q, by omega, m0, ml, B1, B2, we, ?_⟩
    have e1 := B2.2.2.2 _ (mem_coe.2 (rs (mem_coe.1 j2.2.1)))
    by_cases e : c' = a'+y+Q
    · right
      subst e
      by_cases h3 : a+(y-Q) ∈ H.C t
      · right
        intro hh
        have h4 := hh.2 (by rw [show a'+(y-Q) = a'+y-Q by ring, ← c1]; exact j5)
        -- the kept cut is a site whose predecessor stays
        have A1 : Adj (H.C t) (a+(y-Q)) (a+y) := by
          have B0 := adj_tr ag.symm (d1 := y-Q) (d2 := y) m0 (by omega) (by rw [show a'+(y-Q) = a'+y-Q by ring]; exact B1)
          exact B0.of_sub (coe_subset.2 rs) h3 zt
        refine absurd (mem_coe.2 h1) (((H.st t ht).2 _ (mem_coe.2 zt)).2 ⟨⟨_, m, A1, k1, ?_, ?_⟩, fun p hp => by rw [hp.left A1]; exact h4⟩)
        · rw [← j3, wd_eq (by omega) (by omega)]
          refine ⟨by ring, fun i i1 i2 => ?_⟩
          have := raw (y-Q+i) (by omega) (by omega); rw [← add_assoc, ← add_assoc] at this
          rw [this]; congr 1; ring
        · rw [k3, ← j3, we, j4]
      · left
        intro hh; exact h3 (hh.2 (by rw [show a'+(y-Q) = a'+y-Q by ring]; exact j1.1))
    · left
      intro hh
      have := hh.1 (by rw [show a+(y+Q) = m by omega]; exact (mem_sdiff.1 hm).1)
      have := j2.2.2.2 _ (mem_coe.2 this); omega
  · have lt := hA.2.2.1
    have gz : g' = a+y := by
      have h3 := k2.2.2.2 _ (mem_coe.2 zt); have h4 := hA.2.2.2 _ (mem_coe.2 (rs (mem_coe.1 k2.2.1))); omega
    subst gz
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = a+y-m := ⟨_, rfl⟩
    have B2 := one k2 j2 (k4.trans j4.symm) hA
    have c1 : c' = a'+y+Q := by omega
    rw [c1] at B2 j2 j4
    have m0 : 0 ≤ y - Q := by have := hA.2.2.2 _ (mem_coe.2 a0); omega
    have ml : y + Q ≤ l := by have := B2.2.2.2 _ (mem_coe.2 al'); omega
    have B1 : Adj (H.C s) (a'+y-Q) (a'+y) := by
      have := adj_tr ag (d1 := y-Q) (d2 := y) m0 (by omega) (by rw [show a+(y-Q) = m by omega]; exact hA)
      rwa [show a'+(y-Q) = a'+y-Q by ring] at this
    have we : wd w (a'+y-Q) (a'+y) = wd w (a'+y) (a'+y+Q) := by
      rw [j4, ← k4, wd_eq (by omega) (by omega)]
      refine ⟨by omega, fun i i1 i2 => ?_⟩
      have := raw (y-Q+i) (by omega) (by omega); rw [← add_assoc, ← add_assoc] at this
      rw [show a'+y-Q+i = a'+(y-Q)+i by ring, ← this]; congr 1; omega
    refine ⟨Q, by omega, m0, ml, B1, B2, we, ?_⟩
    have e1 := B1.2.2.2 _ (mem_coe.2 (rs (mem_coe.1 j1.1)))
    right
    by_cases e : c = a'+y-Q
    · right; intro hh
      have := hh.2 (by rw [show a'+(y-Q) = a'+y-Q by ring, ← e]; exact j5)
      rw [show a+(y-Q) = m by omega] at this; exact (mem_sdiff.1 hm).2 this
    · left; intro hh
      have := hh.1 (by rw [show a+(y-Q) = m by omega]; exact (mem_sdiff.1 hm).1)
      have := j1.2.2.2 _ (mem_coe.2 this); omega
lemma Dif.symm {a a' : ℤ} {t : ℕ} {y : ℤ} (h : Dif H a a' t y) : Dif H a' a t y := fun hh => h hh.symm
/-- **Lemma D.** Where two copies come apart, the run of equal tokens reaches the end of the window, or one copy is missed. -/
theorem apart {s t0 : ℕ} (hst : s ≤ t0) (ht0 : t0 < R) {a a' l y0 : ℤ} (raw : Same w a a' l) (ag : Ag (H.C s) (H.C s) a a' l) (a0 : a ∈ H.C s) (al : a+l ∈ H.C s) (h0 : 0 < y0) (hl : y0 < l)
    (hs : a'+y0 ∈ H.C s) (hd : Dif H a a' (t0+1) y0) :
    (∃ X, UX w (H.C s) X a' (a'+y0)) ∨ (∃ X, UX w (H.C s) X (a'+y0) (a'+l)) ∨
      ∃ t, s ≤ t ∧ t ≤ t0 ∧ ∃ c, 0 < c ∧ c < l ∧ (a+c ∈ Mis H s t ∨ a'+c ∈ Mis H s t) ∧ ∃ X, UX w (H.C s) X (a'+c) (a'+y0) ∨ UX w (H.C s) X (a'+y0) (a'+c) := by
  have a0' : a' ∈ H.C s := by have := (ag 0 le_rfl (by omega)).1 (by rwa [add_zero]); rwa [add_zero] at this
  have al' : a'+l ∈ H.C s := (ag l (by omega) le_rfl).1 al
  obtain ⟨Lk, hLk⟩ : ∃ Lk : ℤ → Prop, Lk = fun c => ∃ X, UX w (H.C s) X (a'+c) (a'+y0) ∨ UX w (H.C s) X (a'+y0) (a'+c) := ⟨_, rfl⟩
  have L0 : Lk y0 := by rw [hLk]; exact ⟨[], Or.inl ⟨mem_coe.2 hs, mem_coe.2 hs, le_rfl, fun c d h h1 h2 => by have := h.2.2.1; omega⟩⟩
  have ex : ∃ t, s ≤ t ∧ ∃ c, 0 < c ∧ c < l ∧ Lk c ∧ Dif H a a' (t+1) c := ⟨t0, hst, y0, h0, hl, L0, hd⟩
  obtain ⟨t, htt⟩ : ∃ t, t = Nat.find ex := ⟨_, rfl⟩
  have tt0 : t ≤ t0 := htt ▸ Nat.find_min' ex ⟨hst, y0, h0, hl, L0, hd⟩
  obtain ⟨st, c1, p1, p2, p3, p4⟩ : s ≤ t ∧ ∃ c, 0 < c ∧ c < l ∧ Lk c ∧ Dif H a a' (t+1) c := htt ▸ Nat.find_spec ex
  have before : ∀ c, 0 < c → c < l → Lk c → ¬ Dif H a a' t c := by
    intro c q1 q2 q3 q4
    rcases st.eq_or_lt with e | e
    · rw [← e] at q4; exact q4 (ag c q1.le q2.le)
    · have := Nat.find_min' ex (m := t-1) ⟨by omega, c, q1, q2, q3, by rwa [show t-1+1 = t by omega]⟩; omega
  -- the leftmost one
  have ex2 : ∃ k : ℕ, 0 < (k:ℤ) ∧ (k:ℤ) < l ∧ Lk k ∧ Dif H a a' (t+1) k := ⟨c1.toNat, by rw [Int.toNat_of_nonneg p1.le]; exact ⟨p1, p2, p3, p4⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.find ex2 := ⟨_, rfl⟩
  obtain ⟨q1, q2, q3, q4⟩ : 0 < (k:ℤ) ∧ (k:ℤ) < l ∧ Lk k ∧ Dif H a a' (t+1) k := hk ▸ Nat.find_spec ex2
  have left : ∀ c : ℤ, 0 < c → c < k → Lk c → ¬ Dif H a a' (t+1) c := by
    intro c r1 r2 r3 r4
    have := Nat.find_min' ex2 (m := c.toNat) (by rw [Int.toNat_of_nonneg r1.le]; exact ⟨r1, by omega, r3, r4⟩); omega
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = k := ⟨_, rfl⟩
  rw [← hy] at q1 q2 q3 q4 left
  have ht : t < R := by omega
  have rs := H.anti st ht.le
  have rr := H.anti (Nat.le_succ t) (by omega : t+1 ≤ R)
  have bt : a+y ∈ H.C t ↔ a'+y ∈ H.C t := not_not.1 (before y q1 q2 q3)
  have qq : ¬ (a+y ∈ H.C (t+1) ↔ a'+y ∈ H.C (t+1)) := q4
  have both : a+y ∈ H.C t ∧ a'+y ∈ H.C t := by
    by_cases h : a+y ∈ H.C t
    · exact ⟨h, bt.1 h⟩
    · exact absurd (iff_of_false (fun h1 => h (rr h1)) (fun h1 => h (bt.2 (rr h1)))) qq
  -- what a neighbour next to a removed cut gives
  have fin : (∃ Q, 0 < Q ∧ 0 ≤ y-Q ∧ y+Q ≤ l ∧ Adj (H.C s) (a'+y-Q) (a'+y) ∧ Adj (H.C s) (a'+y) (a'+y+Q) ∧ wd w (a'+y-Q) (a'+y) = wd w (a'+y) (a'+y+Q) ∧
      (Dif H a a' t (y+Q) ∨ Dif H a a' t (y-Q) ∨ Dif H a a' (t+1) (y-Q))) → (∃ X, UX w (H.C s) X a' (a'+y0)) ∨ (∃ X, UX w (H.C s) X (a'+y0) (a'+l)) := by
    rintro ⟨Q, Q0, z1, z2, A1, A2, we, alt⟩
    rw [hLk] at q3
    obtain ⟨X, hX⟩ := q3
    -- the run around `y`, extended by one token on each side
    have Lm : ∃ X, UX w (H.C s) X (a'+(y-Q)) (a'+y0) ∨ UX w (H.C s) X (a'+y0) (a'+(y-Q)) := by
      rcases lt_trichotomy y y0 with h | h | h
      · refine ⟨wd w (a'+y) (a'+y+Q), Or.inl ⟨by rw [show a'+(y-Q) = a'+y-Q by ring]; exact A1.1, mem_coe.2 hs, by omega, fun c d hcd h1 h2 => ?_⟩⟩
        have hU : UX w (H.C s) X (a'+y) (a'+y0) := by
          rcases hX with hX | hX
          · exact hX
          · exact absurd hX.2.2.1 (by omega)
        have e2 := A2.2.2.2 _ hU.2.1
        have eX := hU.2.2.2 _ _ A2 le_rfl (by omega)
        have e3 := hcd.2.2.2 _ A1.2.1
        rcases e3 with e3 | e3
        · rw [hU.2.2.2 c d hcd e3 h2, eX]
        · have f1 := A1.2.2.2 _ hcd.1; have f2 := A1.2.2.2 _ hcd.2.1; have := hcd.2.2.1
          rw [show c = a'+y-Q by omega, show d = a'+y by omega]; exact we
      · subst h
        refine ⟨wd w (a'+y) (a'+y+Q), Or.inl ⟨by rw [show a'+(y-Q) = a'+y-Q by ring]; exact A1.1, mem_coe.2 hs, by omega, fun c d hcd h1 h2 => ?_⟩⟩
        have f1 := A1.2.2.2 _ hcd.1; have f2 := A1.2.2.2 _ hcd.2.1; have := hcd.2.2.1
        rw [show c = a'+y-Q by omega, show d = a'+y by omega]; exact we
      · have hU : UX w (H.C s) X (a'+y0) (a'+y) := by
          rcases hX with hX | hX
          · exact absurd hX.2.2.1 (by omega)
          · exact hX
        have := A1.2.2.2 _ hU.1
        exact ⟨X, Or.inr ⟨hU.1, by rw [show a'+(y-Q) = a'+y-Q by ring]; exact A1.1, by omega, fun c d hcd h1 h2 => hU.2.2.2 c d hcd h1 (by omega)⟩⟩
    have Lp : ∃ X, UX w (H.C s) X (a'+(y+Q)) (a'+y0) ∨ UX w (H.C s) X (a'+y0) (a'+(y+Q)) := by
      rcases lt_trichotomy y y0 with h | h | h
      · have hU : UX w (H.C s) X (a'+y) (a'+y0) := by
          rcases hX with hX | hX
          · exact hX
          · exact absurd hX.2.2.1 (by omega)
        have := A2.2.2.2 _ hU.2.1
        exact ⟨X, Or.inl ⟨by rw [← add_assoc]; exact A2.2.1, hU.2.1, by omega, fun c d hcd h1 h2 => hU.2.2.2 c d hcd (by omega) h2⟩⟩
      · subst h
        refine ⟨wd w (a'+y) (a'+y+Q), Or.inr ⟨mem_coe.2 hs, by rw [← add_assoc]; exact A2.2.1, by omega, fun c d hcd h1 h2 => ?_⟩⟩
        have f1 := A2.2.2.2 _ hcd.1; have f2 := A2.2.2.2 _ hcd.2.1; have := hcd.2.2.1
        rw [show c = a'+y by omega, show d = a'+y+Q by omega]
      · refine ⟨wd w (a'+y) (a'+y+Q), Or.inr ⟨mem_coe.2 hs, by rw [← add_assoc]; exact A2.2.1, by omega, fun c d hcd h1 h2 => ?_⟩⟩
        have hU : UX w (H.C s) X (a'+y0) (a'+y) := by
          rcases hX with hX | hX
          · exact absurd hX.2.2.1 (by omega)
          · exact hX
        have e2 := A1.2.2.2 _ hU.1
        have eX := hU.2.2.2 _ _ A1 (by omega) le_rfl
        rcases hcd.2.2.2 _ A1.2.1 with e3 | e3
        · have f1 := A2.2.2.2 _ hcd.1; have f2 := A2.2.2.2 _ hcd.2.1; have := hcd.2.2.1
          rw [show c = a'+y by omega, show d = a'+y+Q by omega]
        · rw [hU.2.2.2 c d hcd h1 e3, ← eX, we]
    by_cases b1 : y - Q = 0
    · left
      obtain ⟨X', hX' | hX'⟩ := Lm
      · rw [b1, add_zero] at hX'; exact ⟨X', hX'⟩
      · exact absurd hX'.2.2.1 (by omega)
    by_cases b2 : y + Q = l
    · right
      obtain ⟨X', hX' | hX'⟩ := Lp
      · exact absurd hX'.2.2.1 (by omega)
      · rw [b2] at hX'; exact ⟨X', hX'⟩
    exfalso
    rcases alt with h | h | h
    · exact before (y+Q) (by omega) (by omega) (by rw [hLk]; exact Lp) h
    · exact before (y-Q) (by omega) (by omega) (by rw [hLk]; exact Lm) h
    · exact left (y-Q) (by omega) (by omega) (by rw [hLk]; exact Lm) h
  -- the pair type at time `s` is the same in both copies
  have ty : ∀ {u v}, Site w (H.C s) u v (a+y) ↔ Site w (H.C s) u v (a'+y) := by
    intro u v
    constructor
    · exact site_tr raw ag le_rfl q1 q2 le_rfl (by rw [add_zero]; exact a0) al
    · exact site_tr raw.symm ag.symm le_rfl q1 q2 le_rfl (by rw [add_zero]; exact a0') al'
  have sty : ∀ z ∈ H.C t, (0 < z ∧ z < n) → ∃ u v, Site w (H.C s) u v z := by
    intro z hz ⟨z1, z2⟩
    obtain ⟨p, hp⟩ := H.pred (by omega : s ≤ R) (rs hz) z1; obtain ⟨q, hq⟩ := H.succ (by omega : s ≤ R) (rs hz) z2
    exact ⟨_, _, p, q, hp, hq, rfl, rfl⟩
  have bd1 := H.sub (by omega) a0; have bd2 := H.sub (by omega) al; have bd3 := H.sub (by omega) a0'; have bd4 := H.sub (by omega) al'
  by_cases h : a+y ∈ H.C (t+1)
  · have h2 : a'+y ∈ H.C t \ H.C (t+1) := mem_sdiff.2 ⟨both.2, fun h' => qq (iff_of_true h h')⟩
    by_cases hf : ∃ m ∈ H.C t \ H.C (t+1), Adj (H.C s) (a+y) m ∨ Adj (H.C s) m (a+y)
    · obtain ⟨m, hm, hA⟩ := hf
      rcases fin (near st ht raw ag a0 al q1 q2 h h2 hm hA) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · push Not at hf
      right; right
      refine ⟨t, st, tt0, y, q1, q2, Or.inl (mem_Mis.2 ⟨h, ⟨_, h2, ?_⟩, hf⟩), by rw [hLk] at q3; exact q3⟩
      obtain ⟨u, v, huv⟩ := sty _ both.2 ⟨by omega, by omega⟩
      exact ⟨u, v, huv, ty.2 huv⟩
  · have h1 : a+y ∈ H.C t \ H.C (t+1) := mem_sdiff.2 ⟨both.1, h⟩
    have h2 : a'+y ∈ H.C (t+1) := by by_contra h'; exact qq (iff_of_false h h')
    by_cases hf : ∃ m ∈ H.C t \ H.C (t+1), Adj (H.C s) (a'+y) m ∨ Adj (H.C s) m (a'+y)
    · obtain ⟨m, hm, hA⟩ := hf
      obtain ⟨Q, Q0, z1, z2, A1, A2, we, alt⟩ := near st ht raw.symm ag.symm a0' al' q1 q2 h2 h1 hm hA
      have T1 := adj_tr ag (d1 := y-Q) (d2 := y) z1 q2.le (by rw [show a+(y-Q) = a+y-Q by ring]; exact A1)
      have T2 := adj_tr ag (d1 := y) (d2 := y+Q) q1.le z2 (by rw [← add_assoc]; exact A2)
      have wt : ∀ {d1 d2 : ℤ}, 0 ≤ d1 → d1 ≤ d2 → d2 ≤ l → wd w (a+d1) (a+d2) = wd w (a'+d1) (a'+d2) := by
        intro d1 d2 e1 e2 e3; rw [wd_eq (by omega) (by omega)]; exact ⟨by ring, raw.sub e1 (by omega)⟩
      rcases fin ⟨Q, Q0, z1, z2, by rw [show a'+y-Q = a'+(y-Q) by ring]; exact T1, by rw [add_assoc]; exact T2, by
        rw [show a'+y-Q = a'+(y-Q) by ring, add_assoc, ← wt z1 (by omega) q2.le, ← wt q1.le (by omega) z2, show a+(y-Q) = a+y-Q by ring, ← add_assoc]; exact we, by
        rcases alt with h | h | h
        exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr h.symm)]⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · push Not at hf
      right; right
      refine ⟨t, st, tt0, y, q1, q2, Or.inr (mem_Mis.2 ⟨h2, ⟨_, h1, ?_⟩, hf⟩), by rw [hLk] at q3; exact q3⟩
      obtain ⟨u, v, huv⟩ := sty _ both.1 ⟨by omega, by omega⟩
      exact ⟨u, v, huv, ty.1 huv⟩
end RP
