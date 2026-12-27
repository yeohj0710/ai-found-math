import RePairBound.Shifts

/-! Lemma 5: how much a phase can miss. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
/-- a cut of time `j` inside a phase that begins at `s`: it and its neighbours are common in a variable at time `s`, and step `r` removes it in another copy -/
def Inn (H : Run w n R) (B : Hier w n G) (j s r : ℕ) (b : ℤ) : Prop := ∃ (u : B.V) (o e1 e e2 : ℤ), b = o + e ∧ o ∈ B.Occ u ∧ e1 ∈ Com H B s u ∧ e ∈ Com H B s u ∧ e2 ∈ Com H B s u ∧
  Adj (H.C j) (o+e1) b ∧ Adj (H.C j) b (o+e2) ∧ ∃ o' ∈ B.Occ u, o'+e ∈ H.C r \ H.C (r+1)
/-- all cuts removed in step `r` have the same neighbours at an earlier time -/
lemma removed_type {s r : ℕ} (hsr : s ≤ r) (hr : r < R) {m m' : ℤ} (hm : m ∈ H.C r \ H.C (r+1)) (hm' : m' ∈ H.C r \ H.C (r+1)) {x y : List α} (h : Site w (H.C s) x y m) : Site w (H.C s) x y m' := by
  obtain ⟨g, g', j1, j2, j3, j4, j5, j6⟩ := H.removed hr hm'
  obtain ⟨g0, g0', i1, i2, i3, i4, i5, i6⟩ := H.removed hr hm
  have o1 := j1.2.2.1; have o2 := j2.2.2.1; have o3 := i1.2.2.1; have o4 := i2.2.2.1
  obtain ⟨v1, v2⟩ := (wd_eq o3.le o1.le).1 (i3.trans j3.symm)
  obtain ⟨v3, v4⟩ := (wd_eq o4.le o2.le).1 (i4.trans j4.symm)
  have raw : Same w g0 g (g0'-g0) := by
    intro i h1 h2
    by_cases h : i < m - g0
    · exact v2 i h1 h
    · have := v4 (i-(m-g0)) (by omega) (by omega); convert this using 2 <;> omega
  have s1 := H.anti (show s ≤ r+1 by omega) (by omega)
  have ag := H.replay (T := r+1) (by omega) (by omega) raw i5 (by rw [show g0+(g0'-g0) = g0' by ring]; exact i6) j5 (by rw [show g+(g0'-g0) = g' by omega]; exact j6) s (by omega)
  have := site_tr raw ag (d0 := 0) (d := m-g0) (e := g0'-g0) le_rfl (by omega) (by omega) le_rfl (by rw [add_zero]; exact s1 i5) (by rw [show g0+(g0'-g0) = g0' by ring]; exact s1 i6)
    (by rw [show g0+(m-g0) = m by ring]; exact h)
  rwa [show g+(m-g0) = m' by omega] at this
lemma inn_type {j s r : ℕ} (hsr : s ≤ r) (hr : r < R) {b m : ℤ} (hb : Inn H B j s r b) (hm : m ∈ H.C r \ H.C (r+1)) {x y : List α} (h : Site w (H.C s) x y m) : Site w (H.C s) x y b := by
  obtain ⟨u, o, e1, e, e2, rfl, ho, h1, h0, h2, a1, a2, o', ho', hm'⟩ := hb
  have l1 := a1.2.2.1; have l2 := a2.2.2.1
  have t := removed_type hsr hr hm hm' h
  have b1 := h1.1; have b2 := h2.2.1
  have ag : Ag (H.C s) (H.C s) (o'+e1) (o+e1) (e2-e1) := by
    intro d d1 d2
    have := com_ag H B (by omega : s ≤ R) h1 h2 ho' ho le_rfl (d := e1+d) (by omega) (by omega)
    rwa [← add_assoc, ← add_assoc] at this
  have := site_tr ((B.raw u o' ho' o ho).sub (p := e1) (m := e2-e1) b1 (by omega)) ag (d0 := 0) (d := e-e1) (e := e2-e1) le_rfl (by omega) (by omega) le_rfl
    (by rw [add_zero]; exact h1.2.2 o' ho') (by rw [show o'+e1+(e2-e1) = o'+e2 by ring]; exact h2.2.2 o' ho') (by rw [show o'+e1+(e-e1) = o'+e by ring]; exact t)
  rwa [show o+e1+(e-e1) = o+e by ring] at this
/-- a surviving cut is not next to a removed one -/
lemma inn_far {j s r : ℕ} (hsr : s ≤ r) (hrj : r < j) (hj : j ≤ R) (hns : ¬ Special H r) (hf : H.f s < 2 * H.f r) {b m : ℤ} (hb : Inn H B j s r b) (hm : m ∈ H.C r \ H.C (r+1)) :
    ¬ Adj (H.C s) b m ∧ ¬ Adj (H.C s) m b := by
  have hr : r < R := by omega
  obtain ⟨x, y, hS⟩ : ∃ x y, Site w (H.C s) x y m := by
    obtain ⟨a, c, h1, h2, _⟩ := H.removed hr hm
    have ms := H.anti hsr hr.le (mem_sdiff.1 hm).1
    have := (H.sub hr.le (mem_coe.1 h1.1)).1; have := h1.2.2.1; have := (H.sub hr.le (mem_coe.1 h2.2.1)).2; have := h2.2.2.1
    obtain ⟨p, hp⟩ := H.pred (by omega) ms (by omega); obtain ⟨q, hq⟩ := H.succ (by omega) ms (by omega)
    exact ⟨_, _, p, q, hp, hq, rfl, rfl⟩
  have hSb := inn_type hsr hr hb hm hS
  obtain ⟨u, o, e1, e, e2, rfl, ho, h1, h0, h2, a1, a2, o', ho', hm'⟩ := hb
  have l1 := a1.2.2.1; have l2 := a2.2.2.1
  obtain ⟨g, g', j1, j2, j3, j4, j5, j6⟩ := H.removed hr hm
  obtain ⟨t, t', i1, i2, i3, i4, i5, i6⟩ := H.removed hr hm'
  have o1 := j1.2.2.1; have o2 := j2.2.2.1; have o3 := i1.2.2.1; have o4 := i2.2.2.1
  obtain ⟨v1, v2⟩ := (wd_eq o3.le o1.le).1 (i3.trans j3.symm)
  obtain ⟨v3, v4⟩ := (wd_eq o4.le o2.le).1 (i4.trans j4.symm)
  have raw : Same w t g (g'-g) := by
    intro i h1 h2
    by_cases h : i < m - g
    · exact v2 i h1 (by omega)
    · have := v4 (i-(m-g)) (by omega) (by omega); convert this using 2 <;> omega
  have sr1 := H.anti (show s ≤ r+1 by omega) (by omega)
  have agB := H.replay (T := r+1) (by omega) (by omega) raw i5 (by rw [show t+(g'-g) = t' by omega]; exact i6) j5 (by rw [show g+(g'-g) = g' by ring]; exact j6) s (by omega)
  have jr := H.anti (show r+1 ≤ j by omega) hj
  have bj : o+e ∈ H.C (r+1) := jr a1.2.1
  have rr := H.anti (Nat.le_succ r) (by omega : r+1 ≤ R)
  -- the final neighbours are outside of the block of `m`
  have out : ∀ z ∈ H.C (r+1), z ≤ g ∨ g' ≤ z := by
    intro z hz
    rcases j1.2.2.2 z (rr hz) with h | h
    · exact Or.inl h
    rcases j2.2.2.2 z (rr hz) with h' | h'
    · have : z = m := by omega
      subst this; exact absurd hz (mem_sdiff.1 hm).2
    · exact Or.inr h'
  have bs := H.anti hsr hr.le (rr bj)
  have cu : ∀ d, e1 ≤ d → d ≤ e2 → (o + d ∈ H.C s ↔ o' + d ∈ H.C s) := fun d d1 d2 => com_ag H B (by omega : s ≤ R) h1 h2 ho ho' le_rfl d1 d2
  have cw : ∀ d, e1 ≤ d → d < e2 → w (o+d) = w (o'+d) := fun d d1 d2 => B.raw u o ho o' ho' d (by have := h1.1; omega) (by have := h2.2.1; omega)
  obtain ⟨p, q, hp, hq, wp, wq⟩ := hS
  obtain ⟨p', q', hp', hq', wp', wq'⟩ := hSb
  have p1 := hp'.2.2.2 _ (h1.2.2 o ho); have q1 := hq'.2.2.2 _ (h2.2.2 o ho)
  have y1 := hp.2.2.1; have y2 := hq.2.2.1; have y3 := hp'.2.2.1; have y4 := hq'.2.2.1
  have lx := (wd_eq y1.le y3.le).1 (wp.trans wp'.symm); have ly := (wd_eq y2.le y4.le).1 (wq.trans wq'.symm)
  constructor
  · -- the block lies to the right of `b`
    intro had
    obtain rfl := hp.left had
    obtain rfl := hq'.right had
    have gp : g = o+e := by
      have := had.2.2.2 g (sr1 j5); rcases out _ bj with h | h <;> omega
    have gn : g' ≤ o+e2 := by rcases out _ (jr a2.2.1) with h | h <;> omega
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = q' - (o+e) := ⟨_, rfl⟩
    have sh : ∀ d, 0 ≤ d → d ≤ g'-g → (o+e-Q+d ∈ (H.C s : Set ℤ) ↔ o+e-Q+Q+d ∈ (H.C s : Set ℤ)) := by
      intro d d1 d2
      have k1 := cu (e-Q+d) (by omega) (by omega)
      have k2 := agB d d1 d2
      rw [show o+e-Q+d = o+(e-Q+d) by ring, mem_coe, k1, ← mem_coe, show o'+(e-Q+d) = t+d by omega, k2, show g+d = o+e-Q+Q+d by omega]
    obtain ⟨k, k1, k2⟩ := shift_right (S := (H.C s : Set ℤ)) (c := o+e-Q) (q := Q) (L := g'-g) (by omega) (by omega) (by convert hp' using 1 <;> omega) sh
      (by have := (sh (g'-g) (by omega) le_rfl).2 (by rw [show o+e-Q+Q+(g'-g) = g' by omega]; exact sr1 j6); exact this)
    have pr : ∀ i, 0 ≤ i → i < k*Q → w (o+e-Q+i) = w (o+e-Q+i+Q) := by
      intro i i1 i2
      have k3 := cw (e-Q+i) (by omega) (by omega)
      have k4 := raw i i1 (by omega)
      rw [show o+e-Q+i = o+(e-Q+i) by ring, k3, show o'+(e-Q+i) = t+i by omega, k4]; congr 1; omega
    have k2' : 2 ≤ k := by
      by_contra hc
      have : (k:ℤ)*Q ≤ 1*Q := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    exact uniform_false hsr hr hns hf (c := o+e-Q) (q := Q) (k := k) (by omega) k2' k2 pr (m := q') (β := g) (Or.inr (by omega)) hm j1 (by rw [← k1, show g+(g'-g) = g' by ring]; exact j2)
  · intro had
    obtain rfl := hq.right had
    obtain rfl := hp'.left had
    have gp : g' = o+e := by
      have := had.2.2.2 g' (sr1 j6); rcases out _ bj with h | h <;> omega
    have gn : o+e1 ≤ g := by rcases out _ (jr a1.1) with h | h <;> omega
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = o+e-p' := ⟨_, rfl⟩
    have sh : ∀ d, 0 ≤ d → d ≤ g'-g → (g+d ∈ (H.C s : Set ℤ) ↔ g+Q+d ∈ (H.C s : Set ℤ)) := by
      intro d d1 d2
      have k1 := cu (g+Q+d-o) (by omega) (by omega)
      have k2 := agB d d1 d2
      rw [← k2, show t+d = o'+(g+Q+d-o) by omega, mem_coe, ← k1, ← mem_coe, show o+(g+Q+d-o) = g+Q+d by ring]
    obtain ⟨k, k1, k2⟩ := shift_left (S := (H.C s : Set ℤ)) (c := g) (q := Q) (L := g'-g) (by omega) (by omega) (by convert hq' using 1 <;> omega) sh
      (by have := (sh 0 le_rfl (by omega)).1 (by rw [add_zero]; exact sr1 j5); rwa [add_zero] at this)
    have pr : ∀ i, 0 ≤ i → i < k*Q → w (g+i) = w (g+i+Q) := by
      intro i i1 i2
      have k3 := cw (g+Q+i-o) (by omega) (by omega)
      have k4 := raw i i1 (by omega)
      rw [← k4, show t+i = o'+(g+Q+i-o) by omega, ← k3]; congr 1; ring
    have k2' : 2 ≤ k := by
      by_contra hc
      have : (k:ℤ)*Q ≤ 1*Q := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    exact uniform_false hsr hr hns hf (c := g) (q := Q) (k := k) (by omega) k2' k2 pr (m := p') (β := g) (Or.inl rfl) hm j1 (by rw [← k1, show g+(g'-g) = g' by ring]; exact j2)
/-- a weak bound that needs no condition -/
theorem missed_weak {j s r : ℕ} (hsr : s ≤ r) (hr : r < R) (Q : Finset ℤ) (hQ : ∀ b ∈ Q, Inn H B j s r b) : Q.card ≤ 2 * H.f s := by
  obtain ⟨m, hm⟩ := card_pos.1 (H.pos r hr)
  obtain ⟨a, c, h1, h2, _⟩ := H.removed hr hm
  have ms := H.anti hsr hr.le (mem_sdiff.1 hm).1
  have := (H.sub hr.le (mem_coe.1 h1.1)).1; have := h1.2.2.1; have := (H.sub hr.le (mem_coe.1 h2.2.1)).2; have := h2.2.2.1
  obtain ⟨p, hp⟩ := H.pred (by omega) ms (by omega); obtain ⟨q, hq⟩ := H.succ (by omega) ms (by omega)
  exact H.sites (by omega) (u := wd w p m) (v := wd w m q) Q fun b hb => inn_type hsr hr (hQ b hb) hm ⟨p, q, hp, hq, rfl, rfl⟩
/-- **Lemma 5.** -/
theorem missed {j s r : ℕ} (hsr : s ≤ r) (hrj : r < j) (hj : j ≤ R) (hns : ¬ Special H r) (hf : H.f s < 2 * H.f r) (Q : Finset ℤ) (hQ : ∀ b ∈ Q, Inn H B j s r b) : Q.card + 2 * H.f r ≤ 2 * H.f s := by
  have hr : r < R := by omega
  obtain ⟨m, hm⟩ := card_pos.1 (H.pos r hr)
  obtain ⟨x, y, hS⟩ : ∃ x y, Site w (H.C s) x y m := by
    obtain ⟨a, c, h1, h2, _⟩ := H.removed hr hm
    have ms := H.anti hsr hr.le (mem_sdiff.1 hm).1
    have := (H.sub hr.le (mem_coe.1 h1.1)).1; have := h1.2.2.1; have := (H.sub hr.le (mem_coe.1 h2.2.1)).2; have := h2.2.2.1
    obtain ⟨p, hp⟩ := H.pred (by omega) ms (by omega); obtain ⟨q, hq⟩ := H.succ (by omega) ms (by omega)
    exact ⟨_, _, p, q, hp, hq, rfl, rfl⟩
  have jr := H.anti (show r+1 ≤ j by omega) hj
  have rs := H.anti hsr hr.le
  have rr := H.anti (Nat.le_succ r) (by omega : r+1 ≤ R)
  have Qj : ∀ b ∈ Q, b ∈ H.C (r+1) := fun b hb => by obtain ⟨u, o, e1, e, e2, _, _, _, _, _, a1, _⟩ := hQ b hb; exact jr a1.2.1
  obtain ⟨D, d1, d2, d3⟩ := H.half (t := s) Q (fun b hb => rs (rr (Qj b hb)))
  have dis : Disjoint D (H.C r \ H.C (r+1)) := by
    rw [disjoint_left]; intro b h1 h2; exact (mem_sdiff.1 h2).2 (Qj b (d1 h1))
  have sr1 := H.anti (show s ≤ r+1 by omega) (by omega)
  have := H.mx s (by omega) x y (D ∪ (H.C r \ H.C (r+1))) ?_ ?_
  · rw [card_union_of_disjoint dis] at this
    have e1 : H.f s = (H.C s \ H.C (s+1)).card := rfl
    have e2 : H.f r = (H.C r \ H.C (r+1)).card := rfl
    omega
  · intro b hb; rw [mem_union] at hb
    rcases hb with hb | hb
    · exact inn_type hsr hr (hQ b (d1 hb)) hm hS
    · exact removed_type hsr hr hm hb hS
  · intro a ha b hb hab
    rw [mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact d3 a ha b hb hab
    · exact (inn_far hsr hrj hj hns hf (hQ a (d1 ha)) hb).1 hab
    · exact (inn_far hsr hrj hj hns hf (hQ b (d1 hb)) ha).2 hab
    · exact H.nonadj hr a ha b hb (hab.of_sub (coe_subset.2 rs) (mem_sdiff.1 ha).1 (mem_sdiff.1 hb).1)
end RP
