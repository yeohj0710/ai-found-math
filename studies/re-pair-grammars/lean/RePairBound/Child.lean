import RePairBound.Blocks

/-! One reference: what happens when a copy of the child loses an offset. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
/-- a uniform block seen in another copy -/
lemma ux_tr {S : Set ℤ} {a a1 l x y : ℤ} {Y : List α} (raw : Same w a a1 l) (ag : Ag S S a a1 l) (h0 : 0 ≤ x) (h1 : y ≤ l) (hU : UX w S Y (a+x) (a+y)) : UX w S Y (a1+x) (a1+y) := by
  have xy := hU.2.2.1
  refine ⟨(ag x h0 (by omega)).1 hU.1, (ag y (by omega) h1).1 hU.2.1, by omega, fun c d hcd c1 c2 => ?_⟩
  have l1 := hcd.2.2.1
  have A := adj_tr ag.symm (d1 := c-a1) (d2 := d-a1) (by omega) (by omega) (by rwa [show a1+(c-a1) = c by ring, show a1+(d-a1) = d by ring])
  rw [← hU.2.2.2 _ _ A (by omega) (by omega), wd_eq (by omega) (by omega)]
  refine ⟨by ring, fun i i1 i2 => ?_⟩
  have := raw (c-a1+i) (by omega) (by omega)
  rw [show a+(c-a1)+i = a+(c-a1+i) by ring, this]; congr 1; ring
lemma UX.sub {S : Set ℤ} {Y : List α} {u v u' v' : ℤ} (hU : UX w S Y u v) (hu : u' ∈ S) (hv : v' ∈ S) (h1 : u ≤ u') (h2 : u' ≤ v') (h3 : v' ≤ v) : UX w S Y u' v' :=
  ⟨hu, hv, h2, fun c d hcd c1 c2 => hU.2.2.2 c d hcd (by omega) (by omega)⟩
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
include hB hL hj A in
lemma Dat.left {s : ℕ} (hs : s ≤ j) {a : ℤ} (ha : a + r.1 ∈ B.Occ r.2) (z : ℤ) (Q : Finset ℤ) (hQ : Q ⊆ N) (hU : ∀ d ∈ Q, ∃ Y, UX w (H.C s) Y (a+X d) z) : Q.card ≤ Nat.log 2 n.toNat + 6 := by
  refine A.side hB hL hj hs ha Q hQ (fun d hd => ?_) fun d hd e he hde => ?_
  · obtain ⟨Y, hY⟩ := hU d hd; exact mem_coe.1 hY.1
  · obtain ⟨Y, hY⟩ := hU d hd; obtain ⟨Y', hY'⟩ := hU e he
    exact ⟨Y, hY.sub hY.1 hY'.1 le_rfl (by omega) hY'.2.2.1⟩
include hB hL hj A in
lemma Dat.two {s : ℕ} (hs : s ≤ j) {a : ℤ} (ha : a + r.1 ∈ B.Occ r.2) (z z' : ℤ) (Q : Finset ℤ) (hQ : Q ⊆ N) (hU : ∀ d ∈ Q, ∃ Y, UX w (H.C s) Y z (a+X d) ∨ UX w (H.C s) Y (a+X d) z') :
    Q.card ≤ 2 * (Nat.log 2 n.toNat + 6) := by
  have h1 := A.right hB hL hj hs ha z (Q.filter fun d => ∃ Y, UX w (H.C s) Y z (a+X d)) ((filter_subset _ _).trans hQ) fun d hd => (mem_filter.1 hd).2
  have h2 := A.left hB hL hj hs ha z' (Q.filter fun d => ∃ Y, UX w (H.C s) Y (a+X d) z') ((filter_subset _ _).trans hQ) fun d hd => (mem_filter.1 hd).2
  have : Q ⊆ (Q.filter fun d => ∃ Y, UX w (H.C s) Y z (a+X d)) ∪ (Q.filter fun d => ∃ Y, UX w (H.C s) Y (a+X d) z') := by
    intro d hd; rw [mem_union, mem_filter, mem_filter]
    obtain ⟨Y, h | h⟩ := hU d hd
    · exact Or.inl ⟨hd, Y, h⟩
    · exact Or.inr ⟨hd, Y, h⟩
  have := (card_le_card this).trans (card_union_le _ _); omega
/-- the least and the largest value on a finite set -/
lemma ends_of (Q : Finset ℤ) (X : ℤ → ℤ) : ∃ p q : ℤ, Q.Nonempty → (∃ d ∈ Q, X d = p) ∧ (∃ d ∈ Q, X d = q) ∧ ∀ d ∈ Q, p ≤ X d ∧ X d ≤ q := by
  by_cases ne : Q.Nonempty
  · obtain ⟨d, hd, d1⟩ := exists_min_image Q X ne
    obtain ⟨e, he, e1⟩ := exists_max_image Q X ne
    exact ⟨X d, X e, fun _ => ⟨⟨d, hd, rfl⟩, ⟨e, he, rfl⟩, fun x hx => ⟨d1 x hx, e1 x hx⟩⟩⟩
  · exact ⟨0, 0, fun h => absurd h ne⟩
include hB hj A in
/-- **what happens when a copy of the child loses an offset** -/
theorem Dat.event {st : ℕ → ℕ} (s1 : ∀ t < j, st t ≤ t) (s2 : ∀ t < j, ∀ t', st t ≤ t' → t' ≤ t → st t' = st t) {d : ℤ} (hd : d ∈ N) {o' : ℤ} (ho' : o' ∈ mis H B (T d + 1) r.2 (X d - r.1)) :
    ∃ t0 ≤ T d, o' - r.1 + X d ∈ H.C (st t0) ∧ ∀ p q, p ≤ X d → X d ≤ q → r.1 ≤ p → q ≤ r.1 + B.len r.2 → o' - r.1 + p ∈ H.C (st t0) → o' - r.1 + q ∈ H.C (st t0) →
      ∀ o ∈ B.Occ v, o + p ∈ H.C j → o + q ∈ H.C j → o + X d ∈ H.C j →
        (∃ Y, UX w (H.C (st t0)) Y (o'-r.1+p) (o'-r.1+X d) ∨ UX w (H.C (st t0)) Y (o'-r.1+X d) (o'-r.1+q)) ∨
        ∃ t < j, st t = st t0 ∧ ∃ c, p < c ∧ c < q ∧ (o + c ∈ Mis H (st t) t ∨ o'-r.1+c ∈ Mis H (st t) t) ∧
          ∃ Y, UX w (H.C (st t)) Y (o'-r.1+c) (o'-r.1+X d) ∨ UX w (H.C (st t)) Y (o'-r.1+X d) (o'-r.1+c) := by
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
  rcases p1.eq_or_lt with e | lp
  · left; refine ⟨[], Or.inl ?_⟩; rw [e]; exact ⟨mem_coe.2 xs, mem_coe.2 xs, le_rfl, fun c d hcd c1 c2 => by have := hcd.2.2.1; omega⟩
  rcases q1.eq_or_lt with e | lq
  · left; refine ⟨[], Or.inr ?_⟩; rw [← e]; exact ⟨mem_coe.2 xs, mem_coe.2 xs, le_rfl, fun c d hcd c1 c2 => by have := hcd.2.2.1; omega⟩
  obtain ⟨raw, ag⟩ := A.agr (show st t0 ≤ R by omega) ho (a := o'-r.1) (by rwa [sub_add_cancel]) p0 (show p ≤ q by omega) q0 (an op) (an oq) cp cq
  have e1 : o'-r.1+p+(X d-p) = o'-r.1+X d := by ring
  have e2 : o'-r.1+p+(q-p) = o'-r.1+q := by ring
  have := apart (H := H) s0 (by omega) (y0 := X d - p) raw ag (an op) (by rw [show o+p+(q-p) = o+q by ring]; exact an oq) (by omega) (by omega) (by rw [e1]; exact xs) (by
    intro hh; apply t1; rw [← e1]; refine hh.1 ?_
    rw [show o+p+(X d-p) = o+X d by ring]; exact H.anti (by omega) hj ox)
  rw [e1, e2] at this
  rcases this with ⟨Y, hY⟩ | ⟨Y, hY⟩ | ⟨t, t4, t5, c, c1, c2, hc, Y, hY⟩
  · exact Or.inl ⟨Y, Or.inl hY⟩
  · exact Or.inl ⟨Y, Or.inr hY⟩
  · right
    have := s2 t0 (by omega) t t4 t5
    refine ⟨t, by omega, this, p+c, by omega, by omega, ?_, Y, ?_⟩
    · rw [this, ← add_assoc, ← add_assoc]; exact hc
    · rw [this, ← add_assoc]; exact hY
end RP
