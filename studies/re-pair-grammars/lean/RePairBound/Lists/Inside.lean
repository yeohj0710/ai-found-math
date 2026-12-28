import RePairBound.AllPowers

/-! The main inequality and the bounds for every power, for a word that is a row of separate words. Only the cuts inside the words count, and the rule that lists the words is not part of the size. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP.Li
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G0 : ℕ}
/-- The word `w` is a row of separate words. The rule of the root lists them, and its joins `B.joins B.root` are never removed. `G` is the size of the grammar without the rule of the root. -/
structure Fit (H : Run w n R) (B : Hier w n G0) (G : ℕ) : Prop where
  tj : ∑ v ∈ univ.erase B.root, (B.joins v).card ≤ G
  tr : ∑ v ∈ univ.erase B.root, (B.refs v).card ≤ G
  G1 : 1 ≤ G
  p1 : ∀ t ≤ R, ∀ r ∈ B.refs B.root, ∀ o ∈ B.Occ r.2, o ∈ H.C t ∧ o + B.len r.2 ∈ H.C t
  p2 : ∀ t ≤ R, ∀ q ∈ B.joins B.root, q ∈ H.C t
  p3 : ∀ a p, 0 < p → 0 ≤ a → a + 3*p ≤ n → (∀ i, 0 ≤ i → i < 2*p → w (a+i) = w (a+i+p)) → ∀ q ∈ B.joins B.root, ¬ (a < q ∧ q < a + 3*p)
/-- the cuts inside the words -/
noncomputable def EX (H : Run w n R) (B : Hier w n G0) (t : ℕ) : ℕ := (H.I t \ B.joins B.root).card
variable {H : Run w n R} {B : Hier w n G0} {G : ℕ}
lemma Fit.split (hF : Fit H B G) {t : ℕ} (ht : t ≤ R) : EX H B t + ((B.joins B.root).filter fun q => 0 < q ∧ q < n).card = H.E t := by
  rw [← H.card_I ht, ← card_sdiff_add_card_inter (H.I t) (B.joins B.root)]
  unfold EX; congr 2
  ext q; rw [mem_filter, mem_inter]; unfold Run.I; rw [mem_filter]
  exact ⟨fun h => ⟨⟨hF.p2 t ht q h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
lemma Fit.sum_f (hF : Fit H B G) {s t : ℕ} (h : s ≤ t) (ht : t ≤ R) : EX H B t + ∑ r ∈ Ico s t, H.f r = EX H B s := by
  have a := hF.split ht; have b := hF.split (h.trans ht); have := H.sum_f h ht; omega
lemma Fit.half_f (hF : Fit H B G) {j : ℕ} (hj : j < R) : (j:ℝ) * H.f j ≤ 2 * EX H B (j/2) := by
  have h2 : (j-j/2) * H.f j ≤ ∑ r ∈ Ico (j/2) j, H.f r := by
    have := card_nsmul_le_sum (Ico (j/2) j) (fun r => H.f r) (H.f j) fun r hr => H.f_anti (mem_Ico.1 hr).2.le hj
    rwa [Nat.card_Ico, smul_eq_mul] at this
  have h1 := hF.sum_f (Nat.div_le_self j 2) hj.le
  have h3 : j * H.f j ≤ 2 * ((j - j/2) * H.f j) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast (by omega : j * H.f j ≤ 2 * EX H B (j/2))
/-- below the root the rank stays smaller -/
lemma Fit.low (hF : Fit H B G) {v : B.V} (hv : B.rk v < B.rk B.root) : v ≠ B.root := fun h => by rw [h] at hv; omega
/-- a cube lies inside one word and crosses a join there -/
lemma Fit.factor (hF : Fit H B G) {a p : ℤ} (p0 : 0 < p) (h0 : 0 ≤ a) (h1 : a + 3*p ≤ n) (per : ∀ i, 0 ≤ i → i < 2*p → w (a+i) = w (a+i+p)) :
    ∃ v, v ≠ B.root ∧ ∃ o ∈ B.Occ v, ∃ q ∈ B.joins v, o ≤ a ∧ a + 3*p ≤ o + B.len v ∧ a < o + q ∧ o + q < a + 3*p := by
  have key : ∀ k v, B.rk v = k → B.rk v < B.rk B.root → ∀ o ∈ B.Occ v, o ≤ a → a + 3*p ≤ o + B.len v → ∃ v, v ≠ B.root ∧ ∃ o ∈ B.Occ v, ∃ q ∈ B.joins v, o ≤ a ∧ a + 3*p ≤ o + B.len v ∧ a < o + q ∧ o + q < a + 3*p := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv lo o ho o1 o2
      rcases B.cover v (a-o) (a+3*p-o) (by omega) (by omega) (by omega) with ⟨q, hq, q1, q2⟩ | ⟨r, hr, r1, r2⟩
      · exact ⟨v, hF.low lo, o, ho, q, hq, o1, o2, by omega, by omega⟩
      · obtain ⟨s1, s2, s3, s4⟩ := B.ref v r hr
        exact ih _ (by omega) r.2 rfl (by omega) _ (s4 o ho) (by omega) (by omega)
  rcases B.cover B.root a (a+3*p) h0 (by rw [B.rootn]; exact h1) (by omega) with ⟨q, hq, q1, q2⟩ | ⟨r, hr, r1, r2⟩
  · exact absurd ⟨q1, q2⟩ (hF.p3 a p p0 h0 h1 per q hq)
  · obtain ⟨s1, s2, s3, s4⟩ := B.ref _ r hr
    have := s4 0 B.root0; rw [zero_add] at this
    exact key _ r.2 rfl s3 _ this r1 r2
/-- cube cuts are few -/
theorem cube_bd (hF : Fit H B G) {j : ℕ} (hj : j < R) (Q : Finset ℤ) (hQ : ∀ b ∈ Q, Cub H j b) : Q.card ≤ G * ((Nat.log 2 n.toNat + 1) * 768) * (2 * H.f j) := by
  have ex : ∀ b ∈ Q, ∃ k : (Σ v : B.V, ℤ) × ℕ × ℕ × ℕ, k ∈ ((univ.erase B.root).sigma B.joins) ×ˢ (range (Nat.log 2 n.toNat + 1)) ×ˢ (range 16) ×ˢ (range 48) ∧
      ∃ a c a0 p, Adj (H.C j) a b ∧ Adj (H.C j) b c ∧ Cube H j a0 p ∧ wd w a b = wd w a0 (a0+p) ∧ wd w b c = wd w a0 (a0+p) ∧
        ∃ o ∈ B.Occ k.1.1, o ≤ a0 ∧ a0+3*p ≤ o + B.len k.1.1 ∧ a0 < o + k.1.2 ∧ k.2.1 = Nat.log 2 p.toNat ∧ k.2.2.1 = 8*p.toNat/2^k.2.1 ∧ k.2.2.2 = 8*(o+k.1.2-a0).toNat/2^k.2.1 := by
    intro b hb
    obtain ⟨a, c, a0, p, k1, k2, hc, k3, k4⟩ := hQ b hb
    have p0 := hc.1
    have s1 := H.sub hj.le (mem_coe.1 hc.2.1.1); have s2 := H.sub hj.le (mem_coe.1 hc.2.2.2.1.2.1)
    obtain ⟨v, nr, o, ho, q, hq, q1, q2, q3, q4⟩ := hF.factor p0 s1.1 s2.2 hc.2.2.2.2
    have l1 := Nat.pow_log_le_self 2 (show p.toNat ≠ 0 by omega)
    have l2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p.toNat
    rw [pow_succ] at l2
    have pw : 0 < 2^Nat.log 2 p.toNat := by positivity
    refine ⟨⟨⟨v, q⟩, Nat.log 2 p.toNat, 8*p.toNat/2^Nat.log 2 p.toNat, 8*(o+q-a0).toNat/2^Nat.log 2 p.toNat⟩, ?_, a, c, a0, p, k1, k2, hc, k3, k4, o, ho, q1, q2, q3, rfl, rfl, rfl⟩
    simp only [mem_product, mem_sigma, mem_erase, mem_univ, mem_range, and_true]
    exact ⟨⟨nr, hq⟩, Nat.lt_succ_of_le (Nat.log_mono_right (by omega)), (Nat.div_lt_iff_lt_mul pw).2 (by omega), (Nat.div_lt_iff_lt_mul pw).2 (by omega)⟩
  haveI ii : Nonempty ((Σ v : B.V, ℤ) × ℕ × ℕ × ℕ) := ⟨⟨⟨B.root, 0⟩, 0, 0, 0⟩⟩
  choose! k hk hk2 using ex
  refine (card_fib Q _ k (2*H.f j) hk fun x _ Q' hQ' hx => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · by_cases ne : Q'.Nonempty
    · obtain ⟨b0, hb0⟩ := ne
      obtain ⟨a, c, a0, p, k1, k2, hc, k3, k4, o, ho, q1, q2, q3, e1, e2, e3⟩ := hk2 b0 (hQ' hb0)
      rw [hx b0 hb0] at ho q2 q3 e1 e2 e3
      refine H.type_bound hj (wd w a0 (a0+p)) (wd w a0 (a0+p)) fun b hb => ?_
      obtain ⟨a', c', a0', p', k1', k2', hc', k3', k4', o', ho', q1', q2', q3', e1', e2', e3'⟩ := hk2 b (hQ' hb)
      rw [hx b hb] at ho' q2' q3' e1' e2' e3'
      have p0 := hc.1; have p0' := hc'.1
      obtain ⟨P, hP⟩ : ∃ P, P = 2^x.2.1 := ⟨_, rfl⟩
      have P1 : P ≤ p.toNat := by rw [hP, e1]; exact Nat.pow_log_le_self 2 (by omega)
      have P1' : P ≤ p'.toNat := by rw [hP, e1']; exact Nat.pow_log_le_self 2 (by omega)
      have P0 : 0 < P := by rw [hP]; positivity
      rw [← hP] at e2 e3 e2' e3'
      have m1 := Nat.div_add_mod (8*p.toNat) P; have m2 := Nat.div_add_mod (8*p'.toNat) P
      have m3 := Nat.div_add_mod (8*(o+x.1.2-a0).toNat) P; have m4 := Nat.div_add_mod (8*(o'+x.1.2-a0').toNat) P
      have n1 := Nat.mod_lt (8*p.toNat) P0; have n2 := Nat.mod_lt (8*p'.toNat) P0
      have n3 := Nat.mod_lt (8*(o+x.1.2-a0).toNat) P0; have n4 := Nat.mod_lt (8*(o'+x.1.2-a0').toNat) P0
      rw [← e2] at m1; rw [← e2'] at m2; rw [← e3] at m3; rw [← e3'] at m4
      obtain ⟨rfl, sm⟩ := same_rec le_rfl hj.le hc' hc (j := x.1.2) ho' ho q1' q2' q1 q2 (P := P) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have : wd w a0' (a0'+p') = wd w a0 (a0+p') := by rw [wd_eq (by omega) (by omega)]; exact ⟨by ring, by rwa [add_sub_cancel_left]⟩
      exact ⟨a', c', k1', k2', k3'.trans this, k4'.trans this⟩
    · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
  · rw [card_product, card_product, card_product, card_sigma, card_range, card_range, card_range]
    have := Nat.mul_le_mul_right ((Nat.log 2 n.toNat + 1) * 768) hF.tj
    calc _ = (∑ v ∈ univ.erase B.root, (B.joins v).card) * ((Nat.log 2 n.toNat + 1) * 768) := by ring
      _ ≤ _ := this
variable {h : ℕ} (hB : Deep B h) {L : B.V → ℕ} (hL : ∀ v, L v ≤ (oc B v).card)
include hB in
/-- the last rule in which the three cuts are good; it is not the root -/
theorem desc (hF : Fit H B G) {j : ℕ} (hj : j ≤ R) {b : ℤ} (hb : b ∈ H.I j \ B.joins B.root) : ∃ v o d1 d d2, v ≠ B.root ∧ b = o + d ∧ Wr H B L j v o d1 d d2 ∧
    ((∃ q ∈ B.joins v, d1 < q ∧ q < d2) ∨ ∃ r ∈ B.refs v, r.1 ≤ d1 ∧ d2 ≤ r.1 + B.len r.2 ∧ ¬ (Gd H B L j r.2 (d1-r.1) ∧ Gd H B L j r.2 (d-r.1) ∧ Gd H B L j r.2 (d2-r.1))) := by
  have key : ∀ k v, B.rk v = k → B.rk v < B.rk B.root → ∀ o d1 d d2, b = o + d → Wr H B L j v o d1 d d2 → ∃ v o d1 d d2, v ≠ B.root ∧ b = o + d ∧ Wr H B L j v o d1 d d2 ∧
      ((∃ q ∈ B.joins v, d1 < q ∧ q < d2) ∨ ∃ r ∈ B.refs v, r.1 ≤ d1 ∧ d2 ≤ r.1 + B.len r.2 ∧ ¬ (Gd H B L j r.2 (d1-r.1) ∧ Gd H B L j r.2 (d-r.1) ∧ Gd H B L j r.2 (d2-r.1))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv lo o d1 d d2 e W
      have l := W.lt
      rcases B.cover v d1 d2 W.c1.1 W.c2.2.1 (by omega) with hq | ⟨r, hr, r1, r2⟩
      · exact ⟨v, o, d1, d, d2, hF.low lo, e, W, Or.inl hq⟩
      · by_cases hc : Gd H B L j r.2 (d1-r.1) ∧ Gd H B L j r.2 (d-r.1) ∧ Gd H B L j r.2 (d2-r.1)
        · obtain ⟨s1, s2, s3, s4⟩ := B.ref v r hr
          refine ih _ (by omega) r.2 rfl (by omega) (o+r.1) (d1-r.1) (d-r.1) (d2-r.1) (by omega) ⟨s4 o W.ho, hc.1, hc.2.1, hc.2.2, ?_, ?_⟩
          · rw [show o+r.1+(d1-r.1) = o+d1 by ring, show o+r.1+(d-r.1) = o+d by ring]; exact W.a1
          · rw [show o+r.1+(d2-r.1) = o+d2 by ring, show o+r.1+(d-r.1) = o+d by ring]; exact W.a2
        · exact ⟨v, o, d1, d, d2, hF.low lo, e, W, Or.inr ⟨r, hr, r1, r2, hc⟩⟩
  obtain ⟨a, c, ha, hc⟩ := H.nb hj (mem_sdiff.1 hb).1
  have nb := (mem_sdiff.1 hb).2
  have s1 := H.sub hj (mem_coe.1 ha.1); have s2 := H.sub hj (mem_coe.1 hc.2.1)
  have l1 := ha.2.2.1; have l2 := hc.2.2.1
  rcases B.cover B.root a c s1.1 (by rw [B.rootn]; exact s2.2) (by omega) with ⟨q, hq, q1, q2⟩ | ⟨r, hr, r1, r2⟩
  · exfalso
    have m := mem_coe.2 (hF.p2 j hj q hq)
    have e1 := ha.2.2.2 q m; have e2 := hc.2.2.2 q m
    exact nb ((show q = b by omega) ▸ hq)
  obtain ⟨t1, t2, t3, t4⟩ := B.ref _ r hr
  have t5 := t4 0 B.root0; rw [zero_add] at t5
  have P := hF.p1 j hj r hr
  have mk : ∀ d, r.1 ≤ d → d ≤ r.1 + B.len r.2 → d ∈ H.C j → Gd H B L j r.2 (d-r.1) := fun d d1 d2 hd => by
    refine ⟨by omega, by omega, ?_⟩
    have : mis H B j r.2 (d-r.1) = ∅ := by
      unfold mis; rw [filter_eq_empty_iff]; intro o ho
      have ho := (mem_oc hB).1 ho
      have := (H.replay hj (hB.len0 r.2) (B.raw r.2 r.1 t5 o ho) (P _ t5).1 (P _ t5).2 (P _ ho).1 (P _ ho).2 j le_rfl (d-r.1) (by omega) (by omega)).1 (by rw [add_sub_cancel]; exact mem_coe.2 hd)
      exact not_not.2 (mem_coe.1 this)
    rw [this]; simp
  exact key _ r.2 rfl t3 r.1 (a-r.1) (b-r.1) (c-r.1) (by ring) ⟨t5, mk _ r1 (by omega) (mem_coe.1 ha.1), mk _ (by omega) (by omega) (mem_coe.1 ha.2.1), mk _ (by omega) r2 (mem_coe.1 hc.2.1), by rw [add_sub_cancel, add_sub_cancel]; exact ha, by rw [add_sub_cancel, add_sub_cancel]; exact hc⟩
include hB hL in
/-- windows that cross a join -/
lemma join_bd (hF : Fit H B G) {j : ℕ} (hj : j < R) (Q : Finset ℤ) (hQ : ∀ b ∈ Q, ∃ v o d1 d d2, v ≠ B.root ∧ b = o + d ∧ Wr H B L j v o d1 d d2 ∧ ∃ q ∈ B.joins v, d1 < q ∧ q < d2) : Q.card ≤ (G*2) * (2*H.f j) := by
  have : ∀ b ∈ Q, ∃ k : (Σ v : B.V, ℤ) × Bool, k ∈ ((univ.erase B.root).sigma B.joins) ×ˢ (univ : Finset Bool) ∧ ∃ o d1 d d2, b = o + d ∧ Wr H B L j k.1.1 o d1 d d2 ∧ d1 < k.1.2 ∧ k.1.2 < d2 ∧ (k.2 = true ↔ k.1.2 ≤ d) := by
    intro b hb
    obtain ⟨v, o, d1, d, d2, nr, e, W, q, hq, q1, q2⟩ := hQ b hb
    exact ⟨⟨⟨v, q⟩, decide (q ≤ d)⟩, mem_product.2 ⟨mem_sigma.2 ⟨mem_erase.2 ⟨nr, mem_univ _⟩, hq⟩, mem_univ _⟩, o, d1, d, d2, e, W, q1, q2, by simp⟩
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
  · rw [card_product, card_sigma, card_univ, Fintype.card_bool]; exact Nat.mul_le_mul_right _ hF.tj
/-- all missed cuts -/
lemma missed_sum (hF : Fit H B G) {M u j : ℕ} (hj : j < R) (hu : u ≤ j) {st : ℕ → ℕ} (s1 : ∀ t < j, st t ≤ t) (s4 : ∀ t < j, (t < u → st t = t) ∧ (u ≤ t → M * H.f (st t) ≤ (M+1) * H.f t)) :
    M * ∑ t ∈ range j, (Mis H (st t) t).card ≤ 2 * EX H B u := by
  have h1 : ∀ t ∈ range j, M * (Mis H (st t) t).card ≤ if u ≤ t then 2 * H.f t else 0 := by
    intro t ht; have ht := mem_range.1 ht
    have m := mis_card (H := H) (s1 t ht) (by omega)
    obtain ⟨a, b⟩ := s4 t ht
    split_ifs with h
    · have := b h; have := Nat.mul_le_mul_left M m; nlinarith
    · rw [a (by omega)] at m; rw [show (Mis H (st t) t).card = 0 by rw [a (by omega)]; omega]; simp
  rw [mul_sum]
  refine (sum_le_sum h1).trans ?_
  rw [← sum_filter]
  have : (range j).filter (fun t => u ≤ t) = Ico u j := by ext t; rw [mem_filter, mem_range, mem_Ico]; tauto
  rw [this, ← mul_sum]
  have := hF.sum_f hu hj.le; omega
include hB in
/-- **the new inequality**: no term with `G ^ 2` -/
theorem prop3 (hF : Fit H B G) {j u M : ℕ} (hj : j < R) (hu : u ≤ j) (hM : 2 ≤ M) :
    M * EX H B j ≤ M * ((G*2 + G*((Nat.log 2 n.toNat + 1)*768) + G*(6*(Nat.log 2 n.toNat + 6)*(u + (2*M*(Nat.log 2 n.toNat + 1) + 2)))) * (2*H.f j)) + 40*(Nat.log 2 n.toNat + 6)*h*EX H B u := by
  obtain ⟨st, s1, s2, s3, s4⟩ := phases H (u := u) hM hj
  have hW := missed_sum hF hj hu s1 s4
  have hnu := sum_nu hB H st j; have hmu := sum_mu hB H st j
  obtain ⟨W, eW⟩ : ∃ W, W = ∑ t ∈ range j, (Mis H (st t) t).card := ⟨_, rfl⟩
  rw [← eW] at hW hnu hmu
  obtain ⟨D, hD⟩ : ∃ D, D = Nat.log 2 n.toNat := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = D + 6 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ((range j).image st).card := ⟨_, rfl⟩
  obtain ⟨F, hF2⟩ : ∃ F, F = 2 * H.f j := ⟨_, rfl⟩
  rw [← hP, ← hD] at s3
  rw [← hD, ← hK, ← hF2]
  have hL : ∀ v, thr H B j v ≤ (oc B v).card := fun v => min_le_right _ _
  obtain ⟨S, hS⟩ : ∃ S, S = (univ.erase B.root).sigma B.refs := ⟨_, rfl⟩
  have sS : S ⊆ univ.sigma B.refs := by rw [hS]; exact sigma_mono (erase_subset _ _) fun _ => Subset.rfl
  have cS : S.card ≤ G := by rw [hS, card_sigma]; exact hF.tr
  obtain ⟨m, hm⟩ : ∃ m : (Σ _ : B.V, ℤ × B.V) → ℕ, m = fun k => min F (oc B k.1).card := ⟨_, rfl⟩
  obtain ⟨nu, hn⟩ : ∃ nu : B.V → ℕ, nu = fun U => ∑ o ∈ oc B U, ins H st j o (o+B.len U) := ⟨_, rfl⟩
  obtain ⟨mu, hu'⟩ : ∃ mu : (Σ _ : B.V, ℤ × B.V) → ℕ, mu = fun k => ∑ o ∈ oc B k.1, ins H st j (o+k.2.1) (o+k.2.1+B.len k.2.2) := ⟨_, rfl⟩
  have hnu : ∑ U : B.V, nu U ≤ h * W := by rw [hn]; exact hnu
  have hmu : ∑ k ∈ S, mu k ≤ h * W := (sum_le_sum_of_subset sS).trans (by rw [hu']; exact hmu)
  have kb : ∀ k ∈ S, ∃ b, m k * (Los3 H B (thr H B j) j k).card ≤ F*(P*(2*K)) + 4*K*mu k + m k*b ∧ thr H B j k.2.2 * b ≤ P*(4*K*thr H B j k.2.2) + 16*K*nu k.2.2 ∧ (B.len k.2.2 ≤ 0 → b = 0) := by
    intro k hk
    rw [hS] at hk
    by_cases h0 : B.len k.2.2 ≤ 0
    · refine ⟨0, ?_, by simp, fun _ => rfl⟩
      have : Los3 H B (thr H B j) j k = ∅ := by
        unfold Los3; rw [filter_eq_empty_iff]; rintro d _ ⟨o', d1, d2, W, _, i1, i2, _⟩; have := W.lt; omega
      rw [this]; simp
    · obtain ⟨X, T, A⟩ := los_dat hB (L := thr H B j) hj.le (mem_sigma.1 hk).2
      obtain ⟨a, b1, b2, c0, c1, c2, c3⟩ := A.bound hB hL hj.le s1 s2
      rw [← hD, ← hK, ← hP] at c1 c3; rw [← hD, ← hK] at c2
      refine ⟨b2, ?_, by rw [hn]; exact c3, fun h' => absurd h' h0⟩
      have m1 : m k ≤ F := by rw [hm]; exact min_le_left _ _
      have m2 : m k ≤ (oc B k.1).card := by rw [hm]; exact min_le_right _ _
      calc m k * (Los3 H B (thr H B j) j k).card ≤ m k * (a + b1 + b2) := Nat.mul_le_mul_left _ c0
        _ = m k * a + m k * b1 + m k * b2 := by ring
        _ ≤ F*(P*(2*K)) + 4*K*mu k + m k*b2 := Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul m1 c1) ((Nat.mul_le_mul_right _ m2).trans (by rw [hu']; exact c2))) _
  haveI ii : Nonempty ℕ := ⟨0⟩
  choose! b2 k1 k2 k3 using kb
  -- the last class, child by child
  have perU : ∀ U : B.V, ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * b2 k ≤ ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * (P*(4*K)) + 16*K*nu U := by
    intro U
    by_cases h0 : B.len U ≤ 0
    · rw [sum_eq_zero fun k hk => ?_]
      · exact Nat.zero_le _
      · obtain ⟨h1, h2⟩ := mem_filter.1 hk; rw [k3 k h1 (by rw [h2]; exact h0), mul_zero]
    have ts : ∑ k ∈ S.filter (fun k => k.2.2 = U), m k ≤ thr H B j U := by
      rw [hm, hF2]; exact (sum_le_sum_of_subset (filter_subset_filter _ sS)).trans (thr_sum hB (by omega))
    rcases Nat.eq_zero_or_pos (thr H B j U) with h1 | h1
    · rw [h1, Nat.le_zero, sum_eq_zero_iff] at ts
      rw [sum_eq_zero fun k hk => by rw [ts k hk, zero_mul]]; exact Nat.zero_le _
    · refine Nat.le_of_mul_le_mul_left ?_ h1
      calc thr H B j U * ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * b2 k = ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * (thr H B j U * b2 k) := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * (P*(4*K*thr H B j U) + 16*K*nu U) := sum_le_sum fun k hk => Nat.mul_le_mul_left _ (by
            obtain ⟨h1, h2⟩ := mem_filter.1 hk; have := k2 k h1; rwa [h2] at this)
        _ = thr H B j U * ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * (P*(4*K)) + (∑ k ∈ S.filter (fun k => k.2.2 = U), m k) * (16*K*nu U) := by
            rw [mul_sum, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
        _ ≤ thr H B j U * ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * (P*(4*K)) + thr H B j U * (16*K*nu U) := Nat.add_le_add_left (Nat.mul_le_mul_right _ ts) _
        _ = _ := by ring
  have sb : ∑ k ∈ S, m k * b2 k ≤ G*(F*(P*(4*K))) + 16*K*(h*W) := by
    rw [← sum_fiberwise S (fun k => k.2.2) (fun k => m k * b2 k)]
    refine (sum_le_sum fun U _ => perU U).trans ?_
    rw [sum_add_distrib, sum_fiberwise S (fun k => k.2.2) (fun k => m k * (P*(4*K))), ← mul_sum]
    refine Nat.add_le_add ((sum_le_card_nsmul _ _ (F*(P*(4*K))) fun k _ => Nat.mul_le_mul_right _ (by rw [hm]; exact min_le_left _ _)).trans ?_) (Nat.mul_le_mul_left _ hnu)
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ cS
  have sl : ∑ k ∈ S, m k * (Los3 H B (thr H B j) j k).card ≤ G*(F*(P*(2*K))) + 4*K*(h*W) + (G*(F*(P*(4*K))) + 16*K*(h*W)) := by
    refine (sum_le_sum k1).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ cS) (Nat.mul_le_mul_left _ hmu)) sb
  -- three classes
  obtain ⟨Q1, h1⟩ : ∃ Q : Finset ℤ, ∀ b, b ∈ Q ↔ b ∈ H.I j ∧ ∃ v o d1 d d2, v ≠ B.root ∧ b = o + d ∧ Wr H B (thr H B j) j v o d1 d d2 ∧ ∃ q ∈ B.joins v, d1 < q ∧ q < d2 := ⟨_, fun _ => mem_filter⟩
  obtain ⟨Q2, h2⟩ : ∃ Q : Finset ℤ, ∀ b, b ∈ Q ↔ b ∈ H.I j ∧ Cub H j b := ⟨_, fun _ => mem_filter⟩
  have c1 : Q1.card ≤ (G*2) * F := by rw [hF2]; exact join_bd hB hL hF hj Q1 fun b hb => ((h1 b).1 hb).2
  have c2 : Q2.card ≤ G*((D+1)*768) * F := by rw [hF2, hD]; exact cube_bd hF hj Q2 fun b hb => ((h2 b).1 hb).2
  obtain ⟨Q3, h3⟩ : ∃ Q : (Σ _ : B.V, ℤ × B.V) → ℤ → Finset ℤ, ∀ k d b, b ∈ Q k d ↔ b ∈ H.I j ∧ ∃ o d1 d2, b = o + d ∧ Wr H B (thr H B j) j k.1 o d1 d d2 := ⟨_, fun _ _ _ => mem_filter⟩
  have cov : H.I j \ B.joins B.root ⊆ Q1 ∪ Q2 ∪ S.biUnion fun k => (Los3 H B (thr H B j) j k).biUnion fun d => Q3 k d := by
    intro b hb
    rw [mem_union, mem_union]
    by_cases cb : Cub H j b
    · left; right; exact (h2 b).2 ⟨(mem_sdiff.1 hb).1, cb⟩
    have hb0 := (mem_sdiff.1 hb).1
    obtain ⟨v, o, d1, d, d2, nr, e, V, hq | ⟨r, hr, r1, r2, nc⟩⟩ := desc hB (L := thr H B j) hF hj.le hb
    · left; left; exact (h1 b).2 ⟨hb0, v, o, d1, d, d2, nr, e, V, hq⟩
    · right
      refine mem_biUnion.2 ⟨⟨v, r⟩, by rw [hS]; exact mem_sigma.2 ⟨mem_erase.2 ⟨nr, mem_univ _⟩, hr⟩, mem_biUnion.2 ⟨d, ?_, (h3 _ _ _).2 ⟨hb0, o, d1, d2, e, V⟩⟩⟩
      unfold Los3
      exact mem_filter.2 ⟨mem_Icc.2 ⟨V.c0.1, V.c0.2.1⟩, o, d1, d2, V, by rwa [← e], r1, r2, nc⟩
  have c3 : (S.biUnion fun k => (Los3 H B (thr H B j) j k).biUnion fun d => Q3 k d).card ≤ ∑ k ∈ S, m k * (Los3 H B (thr H B j) j k).card := by
    refine card_biUnion_le.trans (sum_le_sum fun k _ => card_biUnion_le.trans ?_)
    rw [mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun d _ => ?_
    rw [hm, hF2]
    exact off_bd hB hL hj k.1 d (Q3 k d) fun b hb => ((h3 k d b).1 hb).2
  have tot : EX H B j ≤ (G*2)*F + G*((D+1)*768)*F + (G*(F*(P*(2*K))) + 4*K*(h*W) + (G*(F*(P*(4*K))) + 16*K*(h*W))) := by
    unfold EX
    exact (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add c1 c2)) (c3.trans sl)))
  calc M * EX H B j ≤ M * ((G*2)*F + G*((D+1)*768)*F + (G*(F*(P*(2*K))) + 4*K*(h*W) + (G*(F*(P*(4*K))) + 16*K*(h*W)))) := Nat.mul_le_mul_left _ tot
    _ = M * ((G*2 + G*((D+1)*768) + G*(6*K*P)) * F) + 20*K*h*(M*W) := by ring
    _ ≤ M * ((G*2 + G*((D+1)*768) + G*(6*K*(u + (2*M*(D+1)+2)))) * F) + 20*K*h*(2*EX H B u) := by gcongr
    _ = _ := by ring
include hB in
lemma real_step (hF : Fit H B G) {j u M : ℕ} {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (hj : j < R) (hu : u ≤ j) (hM : 2 ≤ M) :
    (M:ℝ) * (j * EX H B j) ≤ M * (G * Λ * (24 * u + 312 * M * Λ) * EX H B (j/2)) + 40 * Λ * h * EX H B u * j := by
  have p := prop3 hB hF hj hu hM
  have p' : (M:ℝ) * EX H B j ≤ M * ((G*2 + G*((Nat.log 2 n.toNat + 1)*768) + G*(6*(Nat.log 2 n.toNat + 6)*(u + (2*M*(Nat.log 2 n.toNat + 1) + 2)))) * (2*H.f j)) + 40*(Nat.log 2 n.toNat + 6)*h*EX H B u := by exact_mod_cast p
  have hf := hF.half_f hj
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Nat.log 2 n.toNat := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  rw [← hD] at p' hΛ
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have G0 : (0:ℝ) ≤ G := by positivity
  have u0 : (0:ℝ) ≤ u := by positivity
  have f0 : (0:ℝ) ≤ H.f j := by positivity
  have j0 : (0:ℝ) ≤ j := by positivity
  have L6 : 6 ≤ Λ := by linarith
  have c : (G:ℝ)*2 + G*((D + 1)*768) + G*(6*(D + 6)*(u + (2*M*(D + 1) + 2))) ≤ G * Λ * (6*u + 78*M*Λ) := by
    have e : (G:ℝ)*2 + G*((D + 1)*768) + G*(6*(D + 6)*(u + (2*M*(D + 1) + 2))) = G * (2 + (D+1)*768 + 6*Λ*(u + (2*M*(D+1)+2))) := by rw [hΛ]; ring
    rw [e, mul_assoc (G:ℝ) Λ]
    refine mul_le_mul_of_nonneg_left ?_ G0
    have a1 : D + 1 = Λ - 5 := by linarith
    rw [a1]
    have a2 : 12 ≤ M*Λ := by nlinarith
    have a3 : 12 * Λ ≤ M*Λ*Λ := by nlinarith
    nlinarith
  have q : (M:ℝ) * EX H B j * j ≤ (M * ((G * Λ * (6*u + 78*M*Λ)) * (2*H.f j)) + 40*Λ*h*EX H B u) * j := by
    refine mul_le_mul_of_nonneg_right (p'.trans ?_) j0
    rw [← hΛ]
    refine add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) _
    rw [hΛ]; rw [hΛ] at c; exact c
  have X0 : 0 ≤ (M:ℝ) * (G * Λ * (6*u + 78*M*Λ)) * 2 := by positivity
  have := mul_le_mul_of_nonneg_left hf X0
  calc (M:ℝ) * (j * EX H B j) = M * EX H B j * j := by ring
    _ ≤ _ := q
    _ = (M:ℝ) * (G * Λ * (6*u + 78*M*Λ)) * 2 * (j * H.f j) + 40*Λ*h*EX H B u*j := by ring
    _ ≤ (M:ℝ) * (G * Λ * (6*u + 78*M*Λ)) * 2 * (2 * EX H B (j/2)) + 40*Λ*h*EX H B u*j := by linarith
    _ = _ := by ring
include hB in
/-- one round: a bound with `j ^ k` gives one with `j ^ (k+1)` -/
theorem round (hF : Fit H B G) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (k : ℕ) {X : ℝ} (X0 : 0 ≤ X) (F : ∀ j < R, (j:ℝ)^k * EX H B j ≤ X) :
    ∀ j < R, (j:ℝ)^(k+1) * EX H B j ≤ cst k * (G^(k+1) * Λ^(k+3) * h * X) := by
  have L6 : 6 ≤ Λ := by have : (0:ℝ) ≤ Nat.log 2 n.toNat := by positivity
                        linarith
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast hF.G1
  have h1' : (1:ℝ) ≤ h := by exact_mod_cast h1
  have L1 : (1:ℝ) ≤ Λ := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 3^k := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by rw [hq]; exact one_le_pow₀ (by norm_num)
  have C1 := cst_pos k
  rw [← hq] at C1
  have eC : cst k = 449280 * q * (432 * q)^k := by unfold cst; rw [hq]
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = cst k * (G^(k+1) * Λ^(k+3) * h * X) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY, eC]; positivity
  rw [← hY]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have E0 : (0:ℝ) ≤ EX H B j := by positivity
    have j0 : (0:ℝ) ≤ j := by positivity
    by_cases c : (j:ℝ) < 7488 * q * (G * Λ^2)
    · have a1 : (j:ℝ) * (j^k * EX H B j) ≤ 7488 * q * (G*Λ^2) * X := mul_le_mul c.le (F j hj) (by positivity) (by positivity)
      have a2 : (1:ℝ) ≤ G^k * (Λ^(k+1) * h) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G1) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ L1) h1')
      calc _ = (j:ℝ) * (j^k * EX H B j) := by ring
        _ ≤ _ := a1
        _ = 7488 * q * ((G*Λ^2 * X) * 1) := by ring
        _ ≤ 7488 * q * ((G*Λ^2 * X) * (G^k * (Λ^(k+1) * h))) := by gcongr
        _ ≤ cst k * ((G*Λ^2 * X) * (G^k * (Λ^(k+1) * h))) := by gcongr
        _ = _ := by rw [hY]; ring
    · push Not at c
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = j / (3744 * q * (G*Λ^2)) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = j / (288 * q * (G*Λ)) := ⟨_, rfl⟩
      have q0 : 0 < q := by linarith
      have Z0 : 0 < 3744 * q * (G*Λ^2) := by positivity
      have W0 : 0 < 288 * q * (G*Λ) := by positivity
      have xj : x * (3744 * q * (G*Λ^2)) = j := by rw [hx]; field_simp
      have yj : y * (288 * q * (G*Λ)) = j := by rw [hy]; field_simp
      have GL : (1:ℝ) ≤ G*Λ := one_le_mul_of_one_le_of_one_le G1 L1
      have GL2 : 288 * q * (G*Λ) ≤ 3744 * q * (G*Λ^2) := by
        have a : (G:ℝ)*Λ ≤ G*Λ^2 := by have : 0 ≤ (G:ℝ)*Λ := by positivity
                                       nlinarith
        exact mul_le_mul (by linarith) a (by positivity) (by positivity)
      have W1 : 1 ≤ 288 * q * (G*Λ) := by nlinarith
      have x2 : 2 ≤ x := by rw [hx, le_div_iff₀ Z0]; linarith
      have y2 : 2 ≤ y := by rw [hy, le_div_iff₀ W0]; linarith
      obtain ⟨m1, m2, m3⟩ := floor_two x2
      obtain ⟨v1, v2, v3⟩ := floor_two y2
      obtain ⟨M, hM⟩ : ∃ M, M = ⌊x⌋₊ := ⟨_, rfl⟩
      obtain ⟨u, hu⟩ : ∃ u, u = ⌊y⌋₊ := ⟨_, rfl⟩
      rw [← hM] at m1 m2 m3; rw [← hu] at v1 v2 v3
      have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have uj : u ≤ j := by
        have : (u:ℝ) ≤ j := by rw [← yj]; nlinarith
        exact_mod_cast this
      have s := real_step hB hF hΛ hj uj m1
      have i := ih (j/2) (by omega) (by omega)
      have jh : (j:ℝ) ≤ 3 * ((j/2 : ℕ):ℝ) := by exact_mod_cast (by omega : j ≤ 3*(j/2))
      have Eh : (0:ℝ) ≤ EX H B (j/2) := by positivity
      have Fu := F u (by omega)
      have jh2 : (j:ℝ)^(k+1) ≤ 3 * q * ((j/2 : ℕ):ℝ)^(k+1) := by
        have := pow_le_pow_left₀ j0 jh (k+1)
        rwa [mul_pow, pow_succ (3:ℝ) k, ← hq, mul_comm q 3] at this
      have i' : (j:ℝ)^(k+1) * EX H B (j/2) ≤ 3 * q * Y := by
        calc _ ≤ 3 * q * ((j/2 : ℕ):ℝ)^(k+1) * EX H B (j/2) := mul_le_mul_of_nonneg_right jh2 Eh
          _ = 3 * q * (((j/2 : ℕ):ℝ)^(k+1) * EX H B (j/2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left i (by positivity)
      have t1 : 6 * q * ((G:ℝ) * Λ * (24 * u + 312 * M * Λ)) ≤ j := by
        have a1 := mul_le_mul_of_nonneg_right m2 Z0.le; have a2 := mul_le_mul_of_nonneg_right v2 W0.le
        rw [xj] at a1; rw [yj] at a2
        nlinarith
      have t1' : (j:ℝ)^k * ((G:ℝ) * Λ * (24 * u + 312 * M * Λ) * EX H B (j/2)) ≤ 1/2 * Y := by
        have p : 0 ≤ (j:ℝ)^k * EX H B (j/2) := by positivity
        have := mul_le_mul_of_nonneg_left t1 p
        refine le_of_mul_le_mul_left (a := 6*q) ?_ (by positivity)
        calc _ = (j:ℝ)^k * EX H B (j/2) * (6 * q * ((G:ℝ) * Λ * (24 * u + 312 * M * Λ))) := by ring
          _ ≤ _ := this
          _ = (j:ℝ)^(k+1) * EX H B (j/2) := by ring
          _ ≤ _ := i'
          _ = _ := by ring
      have t2 : 40 * Λ * h * EX H B u * j * j^k ≤ M * (1/2 * Y) := by
        have q2 : (j:ℝ) ≤ 3/2 * M * (3744 * q * (G*Λ^2)) := by rw [← xj]; exact mul_le_mul_of_nonneg_right m3 Z0.le
        have q3 : (j:ℝ) ≤ 3/2 * u * (288 * q * (G*Λ)) := by rw [← yj]; exact mul_le_mul_of_nonneg_right v3 W0.le
        have q3' := pow_le_pow_left₀ j0 q3 k
        have q4 := mul_le_mul q2 q3' (by positivity) (by positivity)
        have q0' : 0 ≤ 40 * Λ * h * EX H B u := by positivity
        have q5 := mul_le_mul_of_nonneg_left q4 q0'
        have q6 : 0 ≤ 224640 * q * (432 * q)^k * (M * (G^(k+1) * Λ^(k+3) * h)) := by positivity
        have q7 := mul_le_mul_of_nonneg_left Fu q6
        calc _ = 40 * Λ * h * EX H B u * (j * j^k) := by ring
          _ ≤ _ := q5
          _ = 224640 * q * (432 * q)^k * (M * (G^(k+1) * Λ^(k+3) * h)) * (u^k * EX H B u) := by
              rw [show 3/2 * (u:ℝ) * (288 * q * (G*Λ)) = 432 * q * (G * (Λ * u)) by ring, mul_pow, mul_pow, mul_pow]; ring
          _ ≤ _ := q7
          _ = _ := by rw [hY, eC]; ring
      have t3 := mul_le_mul_of_nonneg_left t1' M0.le
      have s' := mul_le_mul_of_nonneg_right s (show 0 ≤ (j:ℝ)^k by positivity)
      have : (M:ℝ) * (j^(k+1) * EX H B j) ≤ M * Y := by
        calc (M:ℝ) * ((j:ℝ)^(k+1) * EX H B j) = (M:ℝ) * (j * EX H B j) * j^k := by ring
          _ ≤ _ := s'
          _ = M * (j^k * (G * Λ * (24 * u + 312 * M * Λ) * EX H B (j/2))) + 40 * Λ * h * EX H B u * j * j^k := by ring
          _ ≤ M * (1/2 * Y) + M * (1/2 * Y) := add_le_add t3 t2
          _ = _ := by ring
      exact le_of_mul_le_mul_left this M0
include hB in
theorem rounds (hF : Fit H B G) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (k : ℕ) :
    ∀ j < R, (j:ℝ)^k * EX H B j ≤ csts k * (EX H B 0 * G^(k*(k+1)/2) * Λ^(k*(k+5)/2) * h^k) := by
  have L0 : 0 ≤ Λ := by rw [hΛ]; positivity
  induction k with
  | zero => intro j hj; have := hF.sum_f (Nat.zero_le j) hj.le; have : (EX H B j : ℝ) ≤ EX H B 0 := (by exact_mod_cast (by omega : EX H B j ≤ EX H B 0)); simpa [csts] using this
  | succ k ih =>
    have c := csts_pos k
    intro j hj
    refine (round hB hF h1 hΛ k (by positivity) ih j hj).trans_eq ?_
    rw [tri1, tri2, pow_add (G:ℝ), pow_add Λ, csts, pow_succ (h:ℝ)]; ring
end RP.Li
