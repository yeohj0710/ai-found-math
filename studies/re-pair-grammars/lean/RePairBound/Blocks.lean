import RePairBound.Copies

/-! Cube cuts are few, and a block that was uniform holds few other cuts. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
variable (H) in
/-- the two tokens at `b` have one word, and somewhere three tokens with this word stand in a row -/
def Cub (j : ℕ) (b : ℤ) : Prop := ∃ a c a0 p, Adj (H.C j) a b ∧ Adj (H.C j) b c ∧ Cube H j a0 p ∧ wd w a b = wd w a0 (a0+p) ∧ wd w b c = wd w a0 (a0+p)
/-- cube cuts are few -/
theorem cube_bd (B : Hier w n G) {j : ℕ} (hj : j < R) (Q : Finset ℤ) (hQ : ∀ b ∈ Q, Cub H j b) : Q.card ≤ G * ((Nat.log 2 n.toNat + 1) * 768) * (2 * H.f j) := by
  have ex : ∀ b ∈ Q, ∃ k : (Σ v : B.V, ℤ) × ℕ × ℕ × ℕ, k ∈ (univ.sigma B.joins) ×ˢ (range (Nat.log 2 n.toNat + 1)) ×ˢ (range 16) ×ˢ (range 48) ∧
      ∃ a c a0 p, Adj (H.C j) a b ∧ Adj (H.C j) b c ∧ Cube H j a0 p ∧ wd w a b = wd w a0 (a0+p) ∧ wd w b c = wd w a0 (a0+p) ∧
        ∃ o ∈ B.Occ k.1.1, o ≤ a0 ∧ a0+3*p ≤ o + B.len k.1.1 ∧ a0 < o + k.1.2 ∧ k.2.1 = Nat.log 2 p.toNat ∧ k.2.2.1 = 8*p.toNat/2^k.2.1 ∧ k.2.2.2 = 8*(o+k.1.2-a0).toNat/2^k.2.1 := by
    intro b hb
    obtain ⟨a, c, a0, p, k1, k2, hc, k3, k4⟩ := hQ b hb
    have p0 := hc.1
    have s1 := H.sub hj.le (mem_coe.1 hc.2.1.1); have s2 := H.sub hj.le (mem_coe.1 hc.2.2.2.1.2.1)
    obtain ⟨v, o, ho, q, hq, q1, q2, q3, q4⟩ := B.factor s1.1 s2.2 (by omega)
    have l1 := Nat.pow_log_le_self 2 (show p.toNat ≠ 0 by omega)
    have l2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p.toNat
    rw [pow_succ] at l2
    have pw : 0 < 2^Nat.log 2 p.toNat := by positivity
    refine ⟨⟨⟨v, q⟩, Nat.log 2 p.toNat, 8*p.toNat/2^Nat.log 2 p.toNat, 8*(o+q-a0).toNat/2^Nat.log 2 p.toNat⟩, ?_, a, c, a0, p, k1, k2, hc, k3, k4, o, ho, q1, q2, q3, rfl, rfl, rfl⟩
    simp only [mem_product, mem_sigma, mem_univ, mem_range, true_and, and_true]
    exact ⟨hq, Nat.lt_succ_of_le (Nat.log_mono_right (by omega)), (Nat.div_lt_iff_lt_mul pw).2 (by omega), (Nat.div_lt_iff_lt_mul pw).2 (by omega)⟩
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
    have := Nat.mul_le_mul_right ((Nat.log 2 n.toNat + 1) * 768) B.totj
    calc _ = (∑ v, (B.joins v).card) * ((Nat.log 2 n.toNat + 1) * 768) := by ring
      _ ≤ _ := this
/-- a uniform block is a grid -/
lemma ux_grid {s : ℕ} (hs : s ≤ R) {X : List α} : ∀ (k : ℕ) (u v : ℤ), (v-u).toNat = k → u < v → UX w (H.C s) X u v → 0 < (X.length:ℤ) ∧ ∃ l : ℕ, 1 ≤ l ∧ u + l*(X.length:ℤ) = v ∧ Uni (H.C s) u X.length l ∧
    (∀ x, 0 ≤ x → x + X.length < l*(X.length:ℤ) → w (u+x) = w (u+x+X.length)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u v hk huv hU
    have b := H.sub hs (mem_coe.1 hU.2.1)
    obtain ⟨u', hu'⟩ := H.succ hs (mem_coe.1 hU.1) (by omega)
    have l1 := hu'.2.2.1
    have l2 : u' ≤ v := by have := hu'.2.2.2 _ hU.2.1; omega
    have e := hU.2.2.2 _ _ hu' le_rfl l2
    obtain ⟨q, hq⟩ : ∃ q : ℤ, q = X.length := ⟨_, rfl⟩
    have e' : u' = u + q := by have := congrArg List.length e; rw [wd_len] at this; omega
    have q0 : 0 < q := by omega
    rw [← hq]
    refine ⟨q0, ?_⟩
    subst e'
    rcases l2.eq_or_lt with h | h
    · refine ⟨1, le_rfl, by rw [← h]; push_cast; ring, fun x x1 x2 => ?_, fun x x1 x2 => by push_cast at x2; omega⟩
      push_cast at x2
      constructor
      · intro hx
        rcases hu'.2.2.2 _ hx with h3 | h3
        · rw [show x - u = 0 by omega]; exact dvd_zero _
        · rw [show x - u = q by omega]
      · intro hx
        rcases lt_or_ge (x-u) q with h3 | h3
        · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) h3 hx; rw [show x = u by omega]; exact hU.1
        · rw [show x = u+q by omega]; exact hu'.2.1
    · obtain ⟨_, l, g1, g2, g3, g4⟩ := ih (v-(u+q)).toNat (by omega) (u+q) v rfl h ⟨hu'.2.1, hU.2.1, h.le, fun c d hcd h1 h2 => hU.2.2.2 c d hcd (by omega) h2⟩
      rw [← hq] at g2 g3 g4
      have ex : ((l+1:ℕ):ℤ)*q = l*q+q := by push_cast; ring
      refine ⟨l+1, by omega, by rw [ex, ← g2]; ring, fun x x1 x2 => ?_, fun x x1 x2 => ?_⟩
      · rw [ex] at x2
        rcases lt_or_ge x (u+q) with h3 | h3
        · constructor
          · intro hx; have := hu'.2.2.2 _ hx; rw [show x - u = 0 by omega]; exact dvd_zero _
          · intro hx; have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hx; rw [show x = u by omega]; exact hU.1
        · rw [g3 x h3 (by omega), show x - u = x - (u+q) + q by ring]; exact (dvd_add_self_right).symm
      · rw [ex] at x2
        rcases lt_or_ge x q with h3 | h3
        · have A := g3.adj q0 (k := 0) (by omega)
          rw [Nat.cast_zero, zero_mul, zero_add, one_mul, add_zero] at A
          have e2 := hU.2.2.2 _ _ A (by omega) (by have : (1:ℤ)*q ≤ l*q := mul_le_mul_of_nonneg_right (by exact_mod_cast g1) q0.le
                                                   omega)
          obtain ⟨_, sm⟩ := wd_sub hu' A (e.trans e2.symm)
          rw [sm x x1 (by omega)]; congr 1; ring
        · have := g4 (x-q) (by omega) (by omega)
          rwa [show u+q+(x-q) = u+x by ring] at this
variable {h : ℕ} (hB : Deep B h) {L : B.V → ℕ} (hL : ∀ v, L v ≤ (oc B v).card)
include hB hL in
/-- **Run lemma.** A block that was uniform holds few cuts that are not cube cuts. -/
theorem run_count {s j : ℕ} (hs : s ≤ j) (hj : j ≤ R) {v : B.V} {o y1 y2 : ℤ} (ho : o ∈ B.Occ v) (y12 : y1 ≤ y2) (g1 : Gd H B L j v y1) (g2 : Gd H B L j v y2)
    (c1 : o+y1 ∈ H.C j) (c2 : o+y2 ∈ H.C j) {X : List α} (hU : UX w (H.C s) X (o+y1) (o+y2)) (Q : Finset ℤ)
    (hQ : ∀ d ∈ Q, ∃ o' d1 d2, Wr H B L j v o' d1 d d2 ∧ ¬ Cub H j (o'+d) ∧ ∃ x, (x = d1 ∨ x = d ∨ x = d2) ∧ y1 ≤ x ∧ x ≤ y2) : Q.card ≤ Nat.log 2 n.toNat + 6 := by
  have dne : ∀ {o'}, o' ∈ B.Occ v → (oc B v).Nonempty := fun ho' => ⟨_, (mem_oc hB).2 ho'⟩
  -- outside the block
  have A1 : (Q.filter fun d => d < y1).card ≤ 1 := by
    have key : ∀ d ∈ Q, d < y1 → ∃ o' d1, Wr H B L j v o' d1 d y1 := by
      intro d hd lt
      obtain ⟨o', d1, d2, W, _, x, hx, x1, x2⟩ := hQ d hd
      have l := W.lt
      have : x = d2 := by omega
      obtain ⟨p, hp, hc⟩ := pick (H := H) (t := j) (v := v) {d1, d2, y1} (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [W.c1.le hL, W.c2.le hL, g1.le hL]) (card_le_three.trans (by norm_num)) (dne W.ho)
      have W' := W.tr hj ((mem_oc hB).1 hp) (hc _ (by simp)) (hc _ (by simp))
      have := W'.a2.2.2.2 _ (mem_coe.2 (hc y1 (by simp)))
      rw [show y1 = d2 by omega]; exact ⟨p, d1, W'⟩
    rw [card_le_one]
    intro d hd e he
    rw [mem_filter] at hd he
    obtain ⟨o1, d1, W1⟩ := key d hd.1 hd.2; obtain ⟨o2, e1, W2⟩ := key e he.1 he.2
    obtain ⟨p, V1, V2⟩ := W1.both hB hL hj W2
    have := V1.a2.left V2.a2; omega
  have A2 : (Q.filter fun d => y2 < d).card ≤ 1 := by
    have key : ∀ d ∈ Q, y2 < d → ∃ o' d2, Wr H B L j v o' y2 d d2 := by
      intro d hd lt
      obtain ⟨o', d1, d2, W, _, x, hx, x1, x2⟩ := hQ d hd
      have l := W.lt
      have : x = d1 := by omega
      obtain ⟨p, hp, hc⟩ := pick (H := H) (t := j) (v := v) {d1, d2, y2} (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [W.c1.le hL, W.c2.le hL, g2.le hL]) (card_le_three.trans (by norm_num)) (dne W.ho)
      have W' := W.tr hj ((mem_oc hB).1 hp) (hc _ (by simp)) (hc _ (by simp))
      have := W'.a1.2.2.2 _ (mem_coe.2 (hc y2 (by simp)))
      rw [show y2 = d1 by omega]; exact ⟨p, d2, W'⟩
    rw [card_le_one]
    intro d hd e he
    rw [mem_filter] at hd he
    obtain ⟨o1, d1, W1⟩ := key d hd.1 hd.2; obtain ⟨o2, e1, W2⟩ := key e he.1 he.2
    obtain ⟨p, V1, V2⟩ := W1.both hB hL hj W2
    have := V1.a1.right V2.a1; omega
  -- inside
  have ins : ∀ d ∈ Q, y1 < d → d < y2 → ∃ d1 d2, Wr H B L j v o d1 d d2 ∧ ¬ Cub H j (o+d) := by
    intro d hd l1 l2
    obtain ⟨o', d1, d2, W, nc, _⟩ := hQ d hd
    have l := W.lt
    obtain ⟨p, hp, hc⟩ := pick (H := H) (t := j) (v := v) ({d1, d2, y1, y2} : Finset ℤ) (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [W.c1.le hL, W.c2.le hL, g1.le hL, g2.le hL]) (card_le_four.trans (by norm_num)) (dne W.ho)
    have hp' := (mem_oc hB).1 hp
    have W' := W.tr hj hp' (hc _ (by simp)) (hc _ (by simp))
    have e1 := W'.a1.2.2.2 _ (mem_coe.2 (hc y1 (by simp))); have e2 := W'.a2.2.2.2 _ (mem_coe.2 (hc y2 (by simp)))
    have tr : ∀ z, y1 ≤ z → z ≤ y2 → p+z ∈ H.C j → o+z ∈ H.C j := fun z z1 z2 hz => (cp_iff hj hp' ho g1.1 y12 g2.2.1 (hc _ (by simp)) (hc _ (by simp)) c1 c2 z1 z2).1 hz
    have V := W'.tr hj ho (tr d1 (by omega) (by omega) (hc _ (by simp))) (tr d2 (by omega) (by omega) (hc _ (by simp)))
    refine ⟨d1, d2, V, fun ⟨a, c, a0, p0, k1, k2, k3, k4, k5⟩ => nc ⟨o'+d1, o'+d2, a0, p0, W.a1, W.a2, k3, ?_, ?_⟩⟩
    · rw [(W.word V).1, ← k4, k1.left V.a1]
    · rw [(W.word V).2, ← k5, k2.right V.a2]
  have A3 : (Q.filter fun d => y1 < d ∧ d < y2).card ≤ Nat.log 2 n.toNat + 2 := by
    rcases y12.eq_or_lt with h | h
    · rw [filter_false_of_mem (fun d _ => by omega)]; simp
    have hn := H.n1
    obtain ⟨q0, l, l1, le, un, pe⟩ := ux_grid (H := H) (hs.trans hj) _ _ _ rfl (by omega : o+y1 < o+y2) hU
    have I0 : Inv H s (o+y1) (y2-y1) X.length l 0 := ⟨q0, by rw [pow_zero]; omega, by rw [pow_zero]; exact hn, by omega, un, pe, by
      rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]; intro x _ hx; omega⟩
    obtain ⟨q, l, i, I⟩ := inv_run hs hj I0 c1 (by rwa [show o+y1+(y2-y1) = o+y2 by ring])
    have q0 := I.q0
    have il : i ≤ Nat.log 2 n.toNat := Nat.le_log_of_pow_le (by norm_num) (by have := I.i2; zify; rw [Int.toNat_of_nonneg (by omega)]; exact_mod_cast this)
    have sub : ((Q.filter fun d => y1 < d ∧ d < y2).image fun d => o + d) ⊆ ((H.C j).filter fun x => o+y1+l*q < x ∧ x ≤ o+y1+(y2-y1)) ∪ {o+y1+q, o+y1+l*q} := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
      obtain ⟨hd, d1, d2⟩ := mem_filter.1 hd
      obtain ⟨e1, e2, V, nc⟩ := ins d hd d1 d2
      rw [mem_union, mem_filter, mem_insert, mem_singleton]
      rcases lt_or_ge (o+y1+l*q) (o+d) with h3 | h3
      · exact Or.inl ⟨mem_coe.1 V.a1.2.1, h3, by omega⟩
      right
      by_contra hn; push Not at hn
      obtain ⟨z, hz⟩ := (I.uni _ (by omega) h3).1 V.a1.2.1
      have z0 : 0 < z := by by_contra hh; have : q*z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos q0.le (by omega); omega
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = k+1 := ⟨(z-1).toNat, by omega⟩
      have ek : o+d = o+y1+(k+1)*q := by have : q*((k:ℤ)+1) = (k+1)*q := by ring
                                         omega
      have kl : k+1 < l := by
        by_contra hh
        have : (l:ℤ)*q ≤ ((k:ℤ)+1)*q := mul_le_mul_of_nonneg_right (by omega) q0.le
        exact hn.2 (by omega)
      have k0 : k ≠ 0 := by rintro rfl; apply hn.1; rw [ek]; push_cast; ring
      have B1 := I.uni.adj q0 (k := k) (by omega)
      have B2 := I.uni.adj q0 (k := k+1) kl
      push_cast at B2
      rw [← ek] at B1 B2
      have C0 := I.uni.adj q0 (k := 0) (by omega); have C1 := I.uni.adj q0 (k := 1) (by omega); have C2 := I.uni.adj q0 (k := 2) (by omega)
      have W1 := I.word (k := k) (by omega); have W2 := I.word (k := k+1) kl
      push_cast at W2
      rw [← ek] at W1 W2
      refine nc ⟨_, _, o+y1, q, B1, B2, ⟨q0, ?_, ?_, ?_, fun x x1 x2 => ?_⟩, W1, W2⟩
      · push_cast at C0; convert C0 using 1 <;> ring
      · push_cast at C1; convert C1 using 1 <;> ring
      · push_cast at C2; convert C2 using 1 <;> ring
      · exact I.per x x1 (by have : (3:ℤ)*q ≤ l*q := mul_le_mul_of_nonneg_right (by omega) q0.le
                             omega)
    have e := card_le_card sub
    rw [card_image_of_injective _ (add_right_injective o)] at e
    have := I.tail
    have := card_union_le ((H.C j).filter fun x => o+y1+l*q < x ∧ x ≤ o+y1+(y2-y1)) {o+y1+q, o+y1+l*q}
    have := card_le_two (a := o+y1+q) (b := o+y1+l*q)
    omega
  have cov : Q ⊆ (((Q.filter fun d => d < y1) ∪ (Q.filter fun d => y2 < d)) ∪ (Q.filter fun d => y1 < d ∧ d < y2)) ∪ {y1, y2} := by
    intro d hd; simp only [mem_union, mem_filter, mem_insert, mem_singleton]
    rcases lt_trichotomy d y1 with h | h | h
    · tauto
    · tauto
    · rcases lt_trichotomy d y2 with h' | h' | h' <;> tauto
  have := card_le_card cov
  have := card_union_le (((Q.filter fun d => d < y1) ∪ (Q.filter fun d => y2 < d)) ∪ (Q.filter fun d => y1 < d ∧ d < y2)) {y1, y2}
  have := card_union_le ((Q.filter fun d => d < y1) ∪ (Q.filter fun d => y2 < d)) (Q.filter fun d => y1 < d ∧ d < y2)
  have := card_union_le (Q.filter fun d => d < y1) (Q.filter fun d => y2 < d)
  have := card_le_two (a := y1) (b := y2)
  omega
end RP
