import RePairBound.Apart
import RePairBound.Types

/-! Copies of a variable, offsets that are cut in most copies, and the last rule in which a window is good. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} (H : Run w n R) (B : Hier w n G)
/-- positions of the copies of `v` -/
noncomputable def oc (v : B.V) : Finset ℤ := @Finset.filter ℤ (· ∈ B.Occ v) (fun _ => Classical.propDecidable _) (Icc 0 n)
/-- lengths are not negative, a copy has at most one parent, and a cut lies strictly inside at most `h` copies -/
structure Deep (B : Hier w n G) (h : ℕ) : Prop where
  len0 : ∀ v, 0 ≤ B.len v
  par : ∀ v v' r r' o o', r ∈ B.refs v → r' ∈ B.refs v' → o ∈ B.Occ v → o' ∈ B.Occ v' → r.2 = r'.2 → 0 < B.len r.2 → o + r.1 = o' + r'.1 → v = v' ∧ r = r' ∧ o = o'
  dep : ∀ z, ∀ Q : Finset (Σ _ : B.V, ℤ), (∀ k ∈ Q, k.2 ∈ B.Occ k.1 ∧ k.2 < z ∧ z < k.2 + B.len k.1) → Q.card ≤ h
variable {B} in
lemma mem_oc {h : ℕ} (hB : Deep B h) {v : B.V} {o : ℤ} : o ∈ oc B v ↔ o ∈ B.Occ v := by
  unfold oc; rw [@Finset.mem_filter ℤ _ (fun _ => Classical.propDecidable _), mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have := B.occ v o h; have := hB.len0 v; omega
/-- the copies of `v` without a cut at offset `x` -/
noncomputable def mis (t : ℕ) (v : B.V) (x : ℤ) : Finset ℤ := (oc B v).filter fun o => o + x ∉ H.C t
variable {H B}
variable {h : ℕ} (hB : Deep B h)
lemma mis_mono {s t : ℕ} (hs : s ≤ t) (ht : t ≤ R) (v : B.V) (x : ℤ) : (mis H B s v x).card ≤ (mis H B t v x).card := by
  refine card_le_card fun o ho => ?_
  unfold mis at ho ⊢; rw [mem_filter] at ho ⊢
  exact ⟨ho.1, fun h' => ho.2 (H.anti hs ht h')⟩
include hB in
lemma mis_zero {v : B.V} {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ B.len v) : (mis H B 0 v x).card = 0 := by
  rw [card_eq_zero]; unfold mis; rw [filter_eq_empty_iff]
  intro o ho; have := B.occ v o ((mem_oc hB).1 ho); rw [H.C0, mem_Icc]; omega
/-- few offsets, each cut in most copies: most copies have all of them -/
lemma pick_card {t : ℕ} {v : B.V} (S : Finset ℤ) (hS : ∀ x ∈ S, 8 * (mis H B t v x).card ≤ (oc B v).card) : 8 * ((oc B v).filter fun o => ∃ x ∈ S, o + x ∉ H.C t).card ≤ S.card * (oc B v).card := by
  have : ((oc B v).filter fun o => ∃ x ∈ S, o + x ∉ H.C t) ⊆ S.biUnion fun x => mis H B t v x := by
    intro o ho; rw [mem_filter] at ho; obtain ⟨h1, x, hx, h2⟩ := ho
    rw [mem_biUnion]; exact ⟨x, hx, by unfold mis; exact mem_filter.2 ⟨h1, h2⟩⟩
  have := (card_le_card this).trans card_biUnion_le
  calc _ ≤ 8 * ∑ x ∈ S, (mis H B t v x).card := Nat.mul_le_mul_left _ this
    _ = ∑ x ∈ S, 8 * (mis H B t v x).card := mul_sum _ _ _
    _ ≤ S.card • (oc B v).card := sum_le_card_nsmul _ _ _ hS
    _ = _ := smul_eq_mul ..
lemma pick {t : ℕ} {v : B.V} (S : Finset ℤ) (hS : ∀ x ∈ S, 8 * (mis H B t v x).card ≤ (oc B v).card) (c : S.card ≤ 7) (ne : (oc B v).Nonempty) : ∃ o ∈ oc B v, ∀ x ∈ S, o + x ∈ H.C t := by
  by_contra hn; push Not at hn
  have h1 := pick_card (H := H) S hS
  rw [filter_true_of_mem hn] at h1
  have := card_pos.2 ne; have := Nat.mul_le_mul_right (oc B v).card c; omega
/-- two copies with cuts at two common offsets agree between them, also earlier -/
lemma cp_ag {t : ℕ} (ht : t ≤ R) {v : B.V} {o o' x y : ℤ} (ho : o ∈ B.Occ v) (ho' : o' ∈ B.Occ v) (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ B.len v)
    (a1 : o+x ∈ H.C t) (a2 : o+y ∈ H.C t) (b1 : o'+x ∈ H.C t) (b2 : o'+y ∈ H.C t) {s : ℕ} (hs : s ≤ t) : Same w (o+x) (o'+x) (y-x) ∧ Ag (H.C s) (H.C s) (o+x) (o'+x) (y-x) := by
  have raw := (B.raw v o ho o' ho').sub (p := x) (m := y-x) h0 (by omega)
  exact ⟨raw, H.replay ht (by omega) raw a1 (by rwa [show o+x+(y-x) = o+y by ring]) b1 (by rwa [show o'+x+(y-x) = o'+y by ring]) s hs⟩
lemma cp_iff {t : ℕ} (ht : t ≤ R) {v : B.V} {o o' x y : ℤ} (ho : o ∈ B.Occ v) (ho' : o' ∈ B.Occ v) (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ B.len v)
    (a1 : o+x ∈ H.C t) (a2 : o+y ∈ H.C t) (b1 : o'+x ∈ H.C t) (b2 : o'+y ∈ H.C t) {z : ℤ} (z1 : x ≤ z) (z2 : z ≤ y) : o+z ∈ H.C t ↔ o'+z ∈ H.C t := by
  have := (cp_ag ht ho ho' h0 hxy h1 a1 a2 b1 b2 le_rfl).2 (z-x) (by omega) (by omega)
  rwa [show o+x+(z-x) = o+z by ring, show o'+x+(z-x) = o'+z by ring] at this
variable (H B) in
/-- offset `x` of `v` is a cut in most copies -/
def Gd (L : B.V → ℕ) (j : ℕ) (v : B.V) (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ B.len v ∧ 8 * (mis H B j v x).card ≤ L v
variable (H B) in
/-- a window of adjacent cuts, all three good -/
structure Wr (L : B.V → ℕ) (j : ℕ) (v : B.V) (o d1 d d2 : ℤ) : Prop where
  ho : o ∈ B.Occ v
  c1 : Gd H B L j v d1
  c0 : Gd H B L j v d
  c2 : Gd H B L j v d2
  a1 : Adj (H.C j) (o+d1) (o+d)
  a2 : Adj (H.C j) (o+d) (o+d2)
variable {L : B.V → ℕ} (hL : ∀ v, L v ≤ (oc B v).card)
lemma Wr.lt {j : ℕ} {v : B.V} {o d1 d d2 : ℤ} (W : Wr H B L j v o d1 d d2) : d1 < d ∧ d < d2 := by
  have := W.a1.2.2.1; have := W.a2.2.2.1; omega
lemma Wr.tr {j : ℕ} (hj : j ≤ R) {v : B.V} {o d1 d d2 : ℤ} (W : Wr H B L j v o d1 d d2) {o' : ℤ} (ho' : o' ∈ B.Occ v) (h1 : o'+d1 ∈ H.C j) (h2 : o'+d2 ∈ H.C j) : Wr H B L j v o' d1 d d2 := by
  have l := W.lt
  have ag := (cp_ag hj W.ho ho' W.c1.1 (by omega) W.c2.2.1 (mem_coe.1 W.a1.1) (mem_coe.1 W.a2.2.1) h1 h2 le_rfl).2
  refine ⟨ho', W.c1, W.c0, W.c2, ?_, ?_⟩
  · have := adj_tr ag (d1 := 0) (d2 := d-d1) le_rfl (by omega) (by rw [add_zero, show o+d1+(d-d1) = o+d by ring]; exact W.a1)
    rwa [add_zero, show o'+d1+(d-d1) = o'+d by ring] at this
  · have := adj_tr ag (d1 := d-d1) (d2 := d2-d1) (by omega) le_rfl (by rw [show o+d1+(d-d1) = o+d by ring, show o+d1+(d2-d1) = o+d2 by ring]; exact W.a2)
    rwa [show o'+d1+(d-d1) = o'+d by ring, show o'+d1+(d2-d1) = o'+d2 by ring] at this
include hL in
lemma Gd.le {j : ℕ} {v : B.V} {x : ℤ} (g : Gd H B L j v x) : 8 * (mis H B j v x).card ≤ (oc B v).card := g.2.2.trans (hL v)
include hB hL in
/-- two windows of one variable in a common copy -/
lemma Wr.both {j : ℕ} (hj : j ≤ R) {v : B.V} {o o' d1 d d2 e1 e e2 : ℤ} (W : Wr H B L j v o d1 d d2) (W' : Wr H B L j v o' e1 e e2) : ∃ o, Wr H B L j v o d1 d d2 ∧ Wr H B L j v o e1 e e2 := by
  obtain ⟨p, hp, hc⟩ := pick (H := H) (t := j) (v := v) {d1, d2, e1, e2} (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [W.c1.le hL, W.c2.le hL, W'.c1.le hL, W'.c2.le hL]) (card_le_four.trans (by norm_num)) ⟨o, (mem_oc hB).2 W.ho⟩
  have hp' := (mem_oc hB).1 hp
  exact ⟨p, W.tr hj hp' (hc _ (by simp)) (hc _ (by simp)), W'.tr hj hp' (hc _ (by simp)) (hc _ (by simp))⟩
include hB hL in
lemma Wr.uniq {j : ℕ} (hj : j ≤ R) {v : B.V} {o o' d1 d d2 d1' d2' : ℤ} (W : Wr H B L j v o d1 d d2) (W' : Wr H B L j v o' d1' d d2') : d1 = d1' ∧ d2 = d2' := by
  obtain ⟨p, g, g'⟩ := W.both hB hL hj W'
  have := g.a1.left g'.a1; have := g.a2.right g'.a2; omega
include hB hL in
lemma Wr.order {j : ℕ} (hj : j ≤ R) {v : B.V} {o o' d1 d d2 e1 e e2 : ℤ} (W : Wr H B L j v o d1 d d2) (W' : Wr H B L j v o' e1 e e2) (hlt : d < e) : d ≤ e1 ∧ d2 ≤ e := by
  obtain ⟨p, g, g'⟩ := W.both hB hL hj W'
  have l := g.lt; have l' := g'.lt
  constructor
  · have := g'.a1.2.2.2 _ g.a1.2.1; omega
  · have := g.a2.2.2.2 _ g'.a1.2.1; omega
lemma Wr.word {j : ℕ} {v : B.V} {o o' d1 d d2 : ℤ} (W : Wr H B L j v o d1 d d2) (W' : Wr H B L j v o' d1 d d2) : wd w (o+d1) (o+d) = wd w (o'+d1) (o'+d) ∧ wd w (o+d) (o+d2) = wd w (o'+d) (o'+d2) := by
  have l := W.lt; have raw := B.raw v o W.ho o' W'.ho
  have h1 := W.c1.1; have h2 := W.c2.2.1
  constructor
  · rw [wd_eq (by omega) (by omega)]; exact ⟨by ring, raw.sub (p := d1) (m := o+d-(o+d1)) h1 (by omega)⟩
  · rw [wd_eq (by omega) (by omega)]; exact ⟨by ring, raw.sub (p := d) (m := o+d2-(o+d)) (by omega) (by omega)⟩
include hB hL in
/-- final cuts at one offset of a variable -/
lemma off_bd {j : ℕ} (hj : j < R) (v : B.V) (d : ℤ) (Q : Finset ℤ) (hQ : ∀ b ∈ Q, ∃ o d1 d2, b = o + d ∧ Wr H B L j v o d1 d d2) : Q.card ≤ min (2 * H.f j) (oc B v).card := by
  refine le_min ?_ ?_
  · by_cases ne : Q.Nonempty
    · obtain ⟨b0, hb0⟩ := ne
      obtain ⟨o0, e1, e2, rfl, W0⟩ := hQ b0 hb0
      refine H.type_bound hj (wd w (o0+e1) (o0+d)) (wd w (o0+d) (o0+e2)) fun b hb => ?_
      obtain ⟨o, d1, d2, rfl, W⟩ := hQ b hb
      obtain ⟨rfl, rfl⟩ := W.uniq hB hL hj.le W0
      exact ⟨_, _, W.a1, W.a2, (W.word W0).1, (W.word W0).2⟩
    · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
  · refine card_le_card_of_injOn (fun b => b - d) (fun b hb => ?_) (fun a _ b _ h => by simpa using h)
    obtain ⟨o, d1, d2, rfl, W⟩ := hQ b hb
    show o + d - d ∈ oc B v
    rw [add_sub_cancel_right]; exact (mem_oc hB).2 W.ho
include hB in
/-- the last rule in which the three cuts are good -/
theorem desc {j : ℕ} (hj : j ≤ R) {b : ℤ} (hb : b ∈ H.I j) : ∃ v o d1 d d2, b = o + d ∧ Wr H B L j v o d1 d d2 ∧
    ((∃ q ∈ B.joins v, d1 < q ∧ q < d2) ∨ ∃ r ∈ B.refs v, r.1 ≤ d1 ∧ d2 ≤ r.1 + B.len r.2 ∧ ¬ (Gd H B L j r.2 (d1-r.1) ∧ Gd H B L j r.2 (d-r.1) ∧ Gd H B L j r.2 (d2-r.1))) := by
  have key : ∀ k v, B.rk v = k → ∀ o d1 d d2, b = o + d → Wr H B L j v o d1 d d2 → ∃ v o d1 d d2, b = o + d ∧ Wr H B L j v o d1 d d2 ∧
      ((∃ q ∈ B.joins v, d1 < q ∧ q < d2) ∨ ∃ r ∈ B.refs v, r.1 ≤ d1 ∧ d2 ≤ r.1 + B.len r.2 ∧ ¬ (Gd H B L j r.2 (d1-r.1) ∧ Gd H B L j r.2 (d-r.1) ∧ Gd H B L j r.2 (d2-r.1))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv o d1 d d2 e W
      have l := W.lt
      rcases B.cover v d1 d2 W.c1.1 W.c2.2.1 (by omega) with hq | ⟨r, hr, r1, r2⟩
      · exact ⟨v, o, d1, d, d2, e, W, Or.inl hq⟩
      · by_cases hc : Gd H B L j r.2 (d1-r.1) ∧ Gd H B L j r.2 (d-r.1) ∧ Gd H B L j r.2 (d2-r.1)
        · obtain ⟨s1, s2, s3, s4⟩ := B.ref v r hr
          refine ih _ (by omega) r.2 rfl (o+r.1) (d1-r.1) (d-r.1) (d2-r.1) (by omega) ⟨s4 o W.ho, hc.1, hc.2.1, hc.2.2, ?_, ?_⟩
          · rw [show o+r.1+(d1-r.1) = o+d1 by ring, show o+r.1+(d-r.1) = o+d by ring]; exact W.a1
          · rw [show o+r.1+(d2-r.1) = o+d2 by ring, show o+r.1+(d-r.1) = o+d by ring]; exact W.a2
        · exact ⟨v, o, d1, d, d2, e, W, Or.inr ⟨r, hr, r1, r2, hc⟩⟩
  obtain ⟨a, c, ha, hc⟩ := H.nb hj hb
  have s1 := H.sub hj (mem_coe.1 ha.1); have s2 := H.sub hj (mem_coe.1 hc.2.1); have s3 := H.sub hj (mem_coe.1 hc.1)
  have only : ∀ o ∈ B.Occ B.root, o = 0 := fun o ho => by have := B.occ _ o ho; rw [B.rootn] at this; omega
  have mk : ∀ d, d ∈ H.C j → Gd H B L j B.root d := fun d hd => by
    refine ⟨(H.sub hj hd).1, by rw [B.rootn]; exact (H.sub hj hd).2, ?_⟩
    have : mis H B j B.root d = ∅ := by
      unfold mis; rw [filter_eq_empty_iff]; intro o ho; rw [only o ((mem_oc hB).1 ho), zero_add]; exact not_not.2 hd
    rw [this]; simp
  exact key _ B.root rfl 0 a b c (by ring) ⟨B.root0, mk _ ha.1, mk _ hc.1, mk _ hc.2.1, by rw [zero_add, zero_add]; exact ha, by rw [zero_add, zero_add]; exact hc⟩
include hB hL in
/-- windows that cross a join -/
lemma join_bd {j : ℕ} (hj : j < R) (Q : Finset ℤ) (hQ : ∀ b ∈ Q, ∃ v o d1 d d2, b = o + d ∧ Wr H B L j v o d1 d d2 ∧ ∃ q ∈ B.joins v, d1 < q ∧ q < d2) : Q.card ≤ (G*2) * (2*H.f j) := by
  have : ∀ b ∈ Q, ∃ k : (Σ v : B.V, ℤ) × Bool, k ∈ (univ.sigma B.joins) ×ˢ (univ : Finset Bool) ∧ ∃ o d1 d d2, b = o + d ∧ Wr H B L j k.1.1 o d1 d d2 ∧ d1 < k.1.2 ∧ k.1.2 < d2 ∧ (k.2 = true ↔ k.1.2 ≤ d) := by
    intro b hb
    obtain ⟨v, o, d1, d, d2, e, W, q, hq, q1, q2⟩ := hQ b hb
    exact ⟨⟨⟨v, q⟩, decide (q ≤ d)⟩, mem_product.2 ⟨mem_sigma.2 ⟨mem_univ _, hq⟩, mem_univ _⟩, o, d1, d, d2, e, W, q1, q2, by simp⟩
  haveI ii : Nonempty ((Σ v : B.V, ℤ) × Bool) := ⟨⟨⟨B.root, 0⟩, true⟩⟩
  choose! k hk hk2 using this
  refine (card_fib Q _ k (2*H.f j) hk fun x _ Q' hQ' hx => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · by_cases ne : Q'.Nonempty
    · obtain ⟨b0, hb0⟩ := ne
      obtain ⟨o0, e1, e, e2, _, W0, q1, q2, q3⟩ := hk2 b0 (hQ' hb0)
      rw [hx b0 hb0] at W0 q1 q2 q3
      refine (off_bd hB hL hj x.1.1 e Q' fun b hb => ?_).trans (min_le_left _ _)
      obtain ⟨o, d1, d, d2, rfl, W, r1, r2, r3⟩ := hk2 b (hQ' hb)
      rw [hx _ hb] at W r1 r2 r3
      have : d = e := by
        rcases lt_trichotomy d e with h | h | h
        · have := W.order hB hL hj.le W0 h; have : (x.1.2 ≤ d ↔ x.1.2 ≤ e) := r3.symm.trans q3; omega
        · exact h
        · have := W0.order hB hL hj.le W h; have : (x.1.2 ≤ d ↔ x.1.2 ≤ e) := r3.symm.trans q3; omega
      subst this; exact ⟨o, d1, d2, rfl, W⟩
    · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
  · rw [card_product, card_sigma, card_univ, Fintype.card_bool]; exact Nat.mul_le_mul_right _ B.totj
end RP
