import RePairBound.Overlap.Split

/-! One reference: the loss of an offset, and why few steps double the token at one offset. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP.Ov
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
variable (H B) in
/-- the lost offsets of one reference -/
structure Dat (L : B.V → ℕ) (j : ℕ) (v : B.V) (r : ℤ × B.V) (N : Finset ℤ) (X : ℤ → ℤ) (T : ℤ → ℕ) : Prop where
  hr : r ∈ B.refs v
  wr : ∀ d ∈ N, ∃ o' d1 d2, Wr H B L j v o' d1 d d2 ∧ ¬ Cub H j (o'+d) ∧ (X d = d1 ∨ X d = d ∨ X d = d2)
  gd : ∀ d ∈ N, Gd H B L j v (X d)
  in1 : ∀ d ∈ N, r.1 ≤ X d
  in2 : ∀ d ∈ N, X d ≤ r.1 + B.len r.2
  T1 : ∀ d ∈ N, T d < j
  T2 : ∀ d ∈ N, ∀ t ≤ T d, 8 * (mis H B t r.2 (X d - r.1)).card ≤ L r.2
  T3 : ∀ d ∈ N, L r.2 < 8 * (mis H B (T d + 1) r.2 (X d - r.1)).card
variable {h : ℕ} (hB : Deep B h) {L : B.V → ℕ} (hL : ∀ v, L v ≤ (oc B v).card)
variable {j : ℕ} (hj : j ≤ R) {v : B.V} {r : ℤ × B.V} {N : Finset ℤ} {X : ℤ → ℤ} {T : ℤ → ℕ} (A : Dat H B L j v r N X T)
include A in
lemma Dat.up {o : ℤ} (ho : o ∈ B.Occ v) : o + r.1 ∈ B.Occ r.2 := (B.ref v r A.hr).2.2.2 o ho
include A in
/-- a copy `o` of `v` and a copy `a + r.1` of the child agree between two common cuts -/
lemma Dat.agr {t : ℕ} (ht : t ≤ R) {o a x y : ℤ} (ho : o ∈ B.Occ v) (ha : a + r.1 ∈ B.Occ r.2) (h0 : r.1 ≤ x) (hxy : x ≤ y) (h1 : y ≤ r.1 + B.len r.2)
    (a1 : o+x ∈ H.C t) (a2 : o+y ∈ H.C t) (b1 : a+x ∈ H.C t) (b2 : a+y ∈ H.C t) : Same w (o+x) (a+x) (y-x) ∧ Ag (H.C t) (H.C t) (o+x) (a+x) (y-x) := by
  have := cp_ag (H := H) ht (A.up ho) ha (x := x-r.1) (y := y-r.1) (by omega) (by omega) (by omega)
    (by rwa [show o+r.1+(x-r.1) = o+x by ring]) (by rwa [show o+r.1+(y-r.1) = o+y by ring]) (by rwa [show a+r.1+(x-r.1) = a+x by ring]) (by rwa [show a+r.1+(y-r.1) = a+y by ring]) le_rfl
  rwa [show o+r.1+(x-r.1) = o+x by ring, show a+r.1+(x-r.1) = a+x by ring, show y-r.1-(x-r.1) = y-x by ring] at this
include hB hL hj A in
/-- few lost offsets lie in one run on one side of a cut -/
lemma Dat.side {s : ℕ} (hs : s ≤ j) {a : ℤ} (ha : a + r.1 ∈ B.Occ r.2) (Q : Finset ℤ) (hQ : Q ⊆ N) (hS : ∀ d ∈ Q, a + X d ∈ H.C s)
    (hU : ∀ d ∈ Q, ∀ e ∈ Q, X d ≤ X e → ∃ Y, UX w (H.C s) Y (a+X d) (a+X e)) : Q.card ≤ Nat.log 2 n.toNat + 6 := by
  by_cases ne : Q.Nonempty
  · obtain ⟨d, hd, d1⟩ := exists_min_image Q X ne
    obtain ⟨e, he, e1⟩ := exists_max_image Q X ne
    obtain ⟨Y, hY⟩ := hU d hd e he (d1 e he)
    have dN := hQ hd; have eN := hQ he
    obtain ⟨o', _, _, W, _⟩ := A.wr d dN
    obtain ⟨o, ho, hc⟩ := pick (H := H) (t := j) (v := v) {X d, X e} (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [(A.gd d dN).le hL, (A.gd e eN).le hL]) (card_le_two.trans (by norm_num)) ⟨o', (mem_oc hB).2 W.ho⟩
    have ho' := (mem_oc hB).1 ho
    have c1 := hc (X d) (by simp); have c2 := hc (X e) (by simp)
    have an := H.anti hs hj
    obtain ⟨raw, ag⟩ := A.agr (hs.trans hj) ho' ha (A.in1 d dN) (d1 e he) (A.in2 e eN) (an c1) (an c2) (hS d hd) (hS e he)
    have hY' := ux_tr (x := 0) (y := X e - X d) raw.symm ag.symm le_rfl le_rfl (by rwa [add_zero, show a+X d+(X e-X d) = a+X e by ring])
    rw [add_zero, show o+X d+(X e-X d) = o+X e by ring] at hY'
    refine run_count hB hL hs hj ho' (d1 e he) (A.gd d dN) (A.gd e eN) c1 c2 hY' Q fun x hx => ?_
    obtain ⟨p, q1, q2, V, nc, hx'⟩ := A.wr x (hQ hx)
    exact ⟨p, q1, q2, V, nc, X x, hx', d1 x hx, e1 x hx⟩
  · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
include hB hL hj A in
lemma Dat.right {s : ℕ} (hs : s ≤ j) {a : ℤ} (ha : a + r.1 ∈ B.Occ r.2) (z : ℤ) (Q : Finset ℤ) (hQ : Q ⊆ N) (hU : ∀ d ∈ Q, ∃ Y, UX w (H.C s) Y z (a+X d)) : Q.card ≤ Nat.log 2 n.toNat + 6 := by
  refine A.side hB hL hj hs ha Q hQ (fun d hd => ?_) fun d hd e he hde => ?_
  · obtain ⟨Y, hY⟩ := hU d hd; exact mem_coe.1 hY.2.1
  · obtain ⟨Y, hY⟩ := hU d hd; obtain ⟨Y', hY'⟩ := hU e he
    exact ⟨Y', hY'.sub hY.2.1 hY'.2.1 hY.2.2.1 (by omega) le_rfl⟩
variable {st : ℕ → ℕ} (s1 : ∀ t < j, st t ≤ t)
include hB hj A s1 in
/-- **what happens when a copy of the child loses an offset** -/
theorem Dat.event {d : ℤ} (hd : d ∈ N) {o' : ℤ} (ho' : o' ∈ mis H B (T d + 1) r.2 (X d - r.1)) :
    ∃ t ≤ T d, o' - r.1 + X d ∈ H.C (st t) ∧ ∀ p q, p < X d → X d < q → r.1 ≤ p → q ≤ r.1 + B.len r.2 → o' - r.1 + p ∈ H.C (st t) → o' - r.1 + q ∈ H.C (st t) →
      ∀ o ∈ B.Occ v, o + p ∈ H.C j → o + q ∈ H.C j → o + X d ∈ H.C j →
        Dbl H t (o+p) (o+X d) ∨ ∃ c, p < c ∧ c < q ∧ (o + c ∈ Mi H (st t) t ∨ o'-r.1+c ∈ Mi H (st t) t) ∧
          ∃ Y, UX w (H.C t) Y (o'-r.1+c) (o'-r.1+X d) ∧ UX w (H.C t) Y (o+c) (o+X d) := by
  unfold mis at ho'
  obtain ⟨h1, h2⟩ := mem_filter.1 ho'
  have hoU := (mem_oc hB).1 h1
  have Tj := A.T1 d hd
  rw [show o' + (X d - r.1) = o'-r.1+X d by ring] at h2
  have x1 := A.in1 d hd; have x2 := A.in2 d hd
  have ex : ∃ t, o'-r.1+X d ∉ H.C (t+1) := ⟨_, h2⟩
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = Nat.find ex := ⟨_, rfl⟩
  have t1 : o'-r.1+X d ∉ H.C (t0+1) := ht0 ▸ Nat.find_spec ex
  have t2 : t0 ≤ T d := ht0 ▸ Nat.find_min' ex h2
  have t3 : o'-r.1+X d ∈ H.C t0 := by
    rcases t0 with _ | t0
    · have := B.occ _ o' hoU; rw [H.C0, mem_Icc]; omega
    · by_contra hh; have := Nat.find_min' ex hh; omega
  have s0 := s1 t0 (by omega)
  have xs := H.anti s0 (by omega) t3
  refine ⟨t0, t2, xs, fun p q p1 q1 p0 q0 cp cq o ho op oq ox => ?_⟩
  have an := H.anti (show st t0 ≤ j by omega) hj
  have an1 := H.anti (show t0+1 ≤ j by omega) hj
  obtain ⟨raw, ag⟩ := A.agr (show st t0 ≤ R by omega) ho (a := o'-r.1) (by rwa [sub_add_cancel]) p0 (show p ≤ q by omega) q0 (an op) (an oq) cp cq
  have e1 : o'-r.1+p+(X d-p) = o'-r.1+X d := by ring
  have e2 : o+p+(X d-p) = o+X d := by ring
  have := split (H := H) s0 (by omega) (y := X d - p) raw ag (an1 op) (by rw [show o+p+(q-p) = o+q by ring]; exact an oq) (by omega) (by omega) (by rw [e2]; exact an1 ox) (by rw [e1]; exact mem_sdiff.2 ⟨t3, t1⟩)
  rw [e1, e2] at this
  rcases this with hD | ⟨c, c1, c2, hc, Y, hY, hY'⟩
  · exact Or.inl hD
  · refine Or.inr ⟨p+c, by omega, by omega, ?_, Y, ?_, ?_⟩
    · rw [← add_assoc, ← add_assoc]; exact hc
    · rw [← add_assoc]; exact hY
    · rw [← add_assoc]; exact hY'
include hB hL hj A in
/-- few lost offsets have one test offset -/
lemma Dat.eqx (x : ℤ) (Q : Finset ℤ) (hQ : Q ⊆ N) (hx : ∀ d ∈ Q, X d = x) : Q.card ≤ Nat.log 2 n.toNat + 6 := by
  by_cases ne : Q.Nonempty
  · obtain ⟨d, hd⟩ := ne
    obtain ⟨o', _, _, W, _⟩ := A.wr d (hQ hd)
    have g := A.gd d (hQ hd); rw [hx d hd] at g
    obtain ⟨o, ho, hc⟩ := pick (H := H) (t := j) (v := v) {x} (by intro z hz; rw [mem_singleton] at hz; subst hz; exact g.le hL) (by simp) ⟨o', (mem_oc hB).2 W.ho⟩
    have c := hc x (by simp)
    refine run_count hB hL le_rfl hj ((mem_oc hB).1 ho) le_rfl g g c c (ux_refl (mem_coe.2 c) []) Q fun e he => ?_
    obtain ⟨p, q1, q2, V, nc, hx'⟩ := A.wr e (hQ he)
    exact ⟨p, q1, q2, V, nc, X e, hx', (hx e he).ge, (hx e he).le⟩
  · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
variable (H B) in
/-- the offset is tied to `p` or to `q` -/
def Tie (j : ℕ) (v : B.V) (p q x : ℤ) : Prop := x = p ∨ x = q ∨ ∃ t < j, ∃ o ∈ B.Occ v, o + p ∈ H.C j ∧ o + x ∈ H.C j ∧ Dbl H t (o+p) (o+x)
include hB hL hj A in
/-- **Doubling.** For one good offset `p` there are few steps of the first kind, and each serves few lost offsets. -/
lemma Dat.dbl {p : ℤ} (gp : Gd H B L j v p) (Q : Finset ℤ) (hQ : Q ⊆ N) (hx : ∀ d ∈ Q, ∃ t < j, ∃ o ∈ B.Occ v, o + p ∈ H.C j ∧ o + X d ∈ H.C j ∧ Dbl H t (o+p) (o+X d)) :
    Q.card ≤ (Nat.log 2 n.toNat + 1) * (Nat.log 2 n.toNat + 6) := by
  have ex : ∀ d ∈ Q, ∃ (t : ℕ) (o l : ℤ), t < j ∧ o ∈ B.Occ v ∧ o + p ∈ H.C j ∧ o + X d ∈ H.C j ∧ p < X d ∧ (∃ Y, UX w (H.C t) Y (o+p) (o+X d)) ∧ Adj (H.C t) (o+p) (o+p+l) ∧ Adj (H.C t) (o+p+l) (o+p+2*l) ∧ o+p+l ∉ H.C (t+1) := by
    intro d hd
    obtain ⟨t, tj, o, ho, op, ox, _, _, lt, hY, l, h1, h2, h3⟩ := hx d hd
    exact ⟨t, o, l, tj, ho, op, ox, by omega, hY, h1, h2, h3⟩
  haveI i1 : Nonempty ℕ := ⟨0⟩
  haveI i2 : Nonempty ℤ := ⟨0⟩
  choose! t o l tj ho op ox px hY a1 a2 a3 using ex
  have l0 : ∀ d ∈ Q, 0 < l d := fun d hd => by have := (a1 d hd).2.2.1; omega
  have lx : ∀ d ∈ Q, 2 * l d ≤ X d - p := by
    intro d hd
    have m := H.anti (show t d + 1 ≤ j by have := tj d hd; omega) hj (ox d hd)
    have m' := H.anti (Nat.le_succ _) (by have := tj d hd; omega) m
    have := px d hd
    have b1 := (a1 d hd).2.2.2 _ (mem_coe.2 m'); have b2 := (a2 d hd).2.2.2 _ (mem_coe.2 m')
    have ne : o d + X d ≠ o d + p + l d := fun h => a3 d hd (h ▸ m)
    omega
  -- a later step has a token at least twice as long
  have dou : ∀ d ∈ Q, ∀ e ∈ Q, t d < t e → 2 * l d ≤ l e := by
    intro d hd e he lt
    obtain ⟨u, hu, hc⟩ := pick (H := H) (t := j) (v := v) {p, X d, X e} (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [gp.le hL, (A.gd d (hQ hd)).le hL, (A.gd e (hQ he)).le hL]) (card_le_three.trans (by norm_num)) ⟨o d, (mem_oc hB).2 (ho d hd)⟩
    have hu := (mem_oc hB).1 hu
    have cp := hc p (by simp); have cd := hc (X d) (by simp); have ce := hc (X e) (by simp)
    have td := tj d hd; have te := tj e he
    have ld := lx d hd; have le := lx e he; have pd := px d hd; have pe := px e he; have l0d := l0 d hd; have l0e := l0 e he
    obtain ⟨_, g1⟩ := cp_ag (H := H) hj (ho d hd) hu gp.1 pd.le (A.gd d (hQ hd)).2.1 (op d hd) (ox d hd) cp cd td.le
    obtain ⟨_, g2⟩ := cp_ag (H := H) hj (ho d hd) hu gp.1 pd.le (A.gd d (hQ hd)).2.1 (op d hd) (ox d hd) cp cd (show t d + 1 ≤ j by omega)
    obtain ⟨_, g3⟩ := cp_ag (H := H) hj (ho e he) hu gp.1 pe.le (A.gd e (hQ he)).2.1 (op e he) (ox e he) cp ce te.le
    have k1 := adj_tr g1 (d1 := l d) (d2 := 2 * l d) (by omega) (by omega) (a2 d hd)
    have k1' := adj_tr g1 (d1 := 0) (d2 := l d) (by omega) (by omega) (by rw [add_zero]; exact a1 d hd)
    have k2 : u + p + l d ∉ H.C (t d + 1) := fun h => a3 d hd (mem_coe.1 ((g2 (l d) (by omega) (by omega)).2 (mem_coe.2 h)))
    have k3 := mem_coe.1 ((g3 (l e) (by omega) (by omega)).1 (a1 e he).2.1)
    have k4 := H.anti (show t d + 1 ≤ t e by omega) (by omega) k3
    have k5 := H.anti (Nat.le_succ _) (by omega) k4
    have b1 := k1.2.2.2 _ (mem_coe.2 k5); have b2 := k1'.2.2.2 _ (mem_coe.2 k5)
    have ne : u + p + l e ≠ u + p + l d := fun h => k2 (h ▸ k4)
    omega
  have lg : ∀ d ∈ Q, ∀ e ∈ Q, t d < t e → Nat.log 2 (l d).toNat < Nat.log 2 (l e).toNat := by
    intro d hd e he lt
    have h1 := dou d hd e he lt; have h2 := l0 d hd
    have h3 := Nat.log_mono_right (b := 2) (show (l d).toNat * 2 ≤ (l e).toNat by omega)
    rw [Nat.log_mul_base (by norm_num) (by omega)] at h3; omega
  have fb := card_fib Q (range (Nat.log 2 n.toNat + 1)) (fun d => Nat.log 2 (l d).toNat) (Nat.log 2 n.toNat + 6) (fun d hd => ?_) fun x _ Q' hQ' hx' => ?_
  · rwa [card_range] at fb
  · rw [mem_range]
    have h1 := H.sub (by have := tj d hd; omega : t d ≤ R) (mem_coe.1 (a1 d hd).1); have h2 := H.sub (by have := tj d hd; omega : t d ≤ R) (mem_coe.1 (a1 d hd).2.1)
    exact Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  · by_cases ne : Q'.Nonempty
    · obtain ⟨e, he, e1⟩ := exists_max_image Q' X ne
      have eQ := hQ' he
      obtain ⟨Y, hU⟩ := hY e eQ
      refine run_count hB hL (tj e eQ).le hj (ho e eQ) (px e eQ).le gp (A.gd e (hQ eQ)) (op e eQ) (ox e eQ) hU Q' fun d hd => ?_
      obtain ⟨a, q1, q2, V, nc, hx1⟩ := A.wr d (hQ (hQ' hd))
      exact ⟨a, q1, q2, V, nc, X d, hx1, (px d (hQ' hd)).le, e1 d hd⟩
    · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
include hB hL hj A in
lemma Dat.tie {p q : ℤ} (gp : Gd H B L j v p) (Q : Finset ℤ) (hQ : Q ⊆ N) (hx : ∀ d ∈ Q, Tie H B j v p q (X d)) :
    Q.card ≤ (Nat.log 2 n.toNat + 3) * (Nat.log 2 n.toNat + 6) := by
  have h1 := A.eqx hB hL hj p (Q.filter fun d => X d = p) ((filter_subset _ _).trans hQ) fun d hd => (mem_filter.1 hd).2
  have h2 := A.eqx hB hL hj q (Q.filter fun d => X d = q) ((filter_subset _ _).trans hQ) fun d hd => (mem_filter.1 hd).2
  have h3 := A.dbl hB hL hj gp (Q.filter fun d => ∃ t < j, ∃ o ∈ B.Occ v, o + p ∈ H.C j ∧ o + X d ∈ H.C j ∧ Dbl H t (o+p) (o+X d)) ((filter_subset _ _).trans hQ) fun d hd => (mem_filter.1 hd).2
  have : Q ⊆ (Q.filter fun d => X d = p) ∪ (Q.filter fun d => X d = q) ∪ (Q.filter fun d => ∃ t < j, ∃ o ∈ B.Occ v, o + p ∈ H.C j ∧ o + X d ∈ H.C j ∧ Dbl H t (o+p) (o+X d)) := by
    intro d hd; rw [mem_union, mem_union, mem_filter, mem_filter, mem_filter]
    rcases hx d hd with h | h | h
    · exact Or.inl (Or.inl ⟨hd, h⟩)
    · exact Or.inl (Or.inr ⟨hd, h⟩)
    · exact Or.inr ⟨hd, h⟩
  have := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  calc _ ≤ _ := this
    _ ≤ (Nat.log 2 n.toNat + 6) + (Nat.log 2 n.toNat + 6) + (Nat.log 2 n.toNat + 1) * (Nat.log 2 n.toNat + 6) := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = _ := by ring
end RP.Ov
