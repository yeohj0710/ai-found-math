import RePairBound.Overlap.Child

/-! The number of lost offsets of one reference. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP.Ov
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
variable (H) in
/-- missed cuts strictly between `a` and `b`, over all steps before `j` -/
noncomputable def ins (st : ℕ → ℕ) (j : ℕ) (a b : ℤ) : ℕ := ∑ t ∈ range j, ((Mi H (st t) t).filter fun z => a < z ∧ z < b).card
variable (H B) in
/-- a missed cut inside the copy of the child is linked to the offset, on its left -/
def Zl (st : ℕ → ℕ) (j : ℕ) (r : ℤ × B.V) (X : ℤ → ℤ) (a : ℤ) (d : ℤ) : Prop := ∃ t < j, ∃ z ∈ Mi H (st t) t, a + r.1 < z ∧ z < a + r.1 + B.len r.2 ∧ ∃ Y, UX w (H.C t) Y z (a+X d)
variable {h : ℕ} (hB : Deep B h) {L : B.V → ℕ} (hL : ∀ v, L v ≤ (oc B v).card)
variable {j : ℕ} (hj : j ≤ R) {v : B.V} {r : ℤ × B.V} {N : Finset ℤ} {X : ℤ → ℤ} {T : ℤ → ℕ} (A : Dat H B L j v r N X T)
variable {st : ℕ → ℕ} (s1 : ∀ t < j, st t ≤ t)
include hB hL hj A in
lemma Dat.cntZ {a : ℤ} (ha : a + r.1 ∈ B.Occ r.2) (Q : Finset ℤ) (hQ : Q ⊆ N) : (Q.filter fun d => Zl H B st j r X a d).card ≤ (Nat.log 2 n.toNat + 6) * ins H st j (a+r.1) (a+r.1+B.len r.2) := by
  have sub : (Q.filter fun d => Zl H B st j r X a d) ⊆ (range j).biUnion fun t => ((Mi H (st t) t).filter fun z => a+r.1 < z ∧ z < a+r.1+B.len r.2).biUnion fun z => Q.filter fun d => ∃ Y, UX w (H.C t) Y z (a+X d) := by
    intro d hd
    obtain ⟨hd, t, ht, z, hz, z1, z2, hY⟩ := mem_filter.1 hd
    exact mem_biUnion.2 ⟨t, mem_range.2 ht, mem_biUnion.2 ⟨z, mem_filter.2 ⟨hz, z1, z2⟩, mem_filter.2 ⟨hd, hY⟩⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  unfold ins; rw [mul_sum]
  refine sum_le_sum fun t ht => card_biUnion_le.trans ?_
  rw [mul_comm]
  have ht' := mem_range.1 ht
  exact sum_le_card_nsmul _ _ _ fun z _ => A.right hB hL hj ht'.le ha z _ ((filter_subset _ _).trans hQ) fun d hd => (mem_filter.1 hd).2
include hB hL hj A s1 in
/-- **The lost offsets of one reference.** -/
theorem Dat.bound : ∃ a b1 b2 : ℕ, N.card ≤ a + b1 + b2 ∧ a ≤ ((range j).image st).card * ((Nat.log 2 n.toNat + 3) * (Nat.log 2 n.toNat + 6)) ∧
    (oc B v).card * b1 ≤ 2 * (Nat.log 2 n.toNat + 6) * ∑ o ∈ oc B v, ins H st j (o+r.1) (o+r.1+B.len r.2) ∧
    L r.2 * b2 ≤ ((range j).image st).card * (2 * ((Nat.log 2 n.toNat + 3) * (Nat.log 2 n.toNat + 6)) * L r.2) + 8 * (Nat.log 2 n.toNat + 6) * ∑ o ∈ oc B r.2, ins H st j o (o+B.len r.2) := by
  obtain ⟨J, hJ⟩ : ∃ J, J = (Nat.log 2 n.toNat + 3) * (Nat.log 2 n.toNat + 6) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Nat.log 2 n.toNat + 6 := ⟨_, rfl⟩
  obtain ⟨Ph, hPh⟩ : ∃ Ph, Ph = (range j).image st := ⟨_, rfl⟩
  rw [← hJ, ← hK, ← hPh]
  have phj : ∀ s ∈ Ph, s ≤ j := by
    intro s hs; rw [hPh] at hs; obtain ⟨t, ht, rfl⟩ := mem_image.1 hs; have := s1 t (mem_range.1 ht); have := mem_range.1 ht; omega
  choose p q hpq using fun s => ends_of (N.filter fun d => s ≤ T d) X
  choose p1 q1 hpq1 using fun s o' => ends_of (N.filter fun d => s ≤ T d ∧ o' - r.1 + X d ∈ H.C s) X
  -- A
  obtain ⟨A1, hA1⟩ : ∃ A1 : Finset ℤ, ∀ d, d ∈ A1 ↔ d ∈ N ∧ ∃ s ∈ Ph, s ≤ T d ∧ Tie H B j v (p s) (q s) (X d) := ⟨_, fun _ => mem_filter⟩
  have cA : A1.card ≤ Ph.card * J := by
    have sub : A1 ⊆ Ph.biUnion fun s => N.filter fun d => s ≤ T d ∧ Tie H B j v (p s) (q s) (X d) := by
      intro d hd; obtain ⟨h1, s, hs, h2⟩ := (hA1 d).1 hd
      exact mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨h1, h2⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ J fun s hs => ?_).trans_eq (smul_eq_mul ..)))
    by_cases ne : (N.filter fun d => s ≤ T d).Nonempty
    · obtain ⟨⟨dp, hp1, hp2⟩, _, _⟩ := hpq s ne
      have gp := A.gd dp (mem_filter.1 hp1).1
      rw [hp2] at gp
      rw [hJ]; exact A.tie hB hL hj gp _ (filter_subset _ _) fun d hd => (mem_filter.1 hd).2.2
    · rw [filter_eq_empty_iff.2 fun d dN hh => ne ⟨d, mem_filter.2 ⟨dN, hh.1⟩⟩]; simp
  -- B1
  obtain ⟨B1, hB1⟩ : ∃ B1 : Finset ℤ, ∀ d, d ∈ B1 ↔ d ∈ N ∧ ∃ p' q', Gd H B L j v p' ∧ Gd H B L j v q' ∧ ∀ o ∈ B.Occ v, o + p' ∈ H.C j → o + q' ∈ H.C j → o + X d ∈ H.C j → Zl H B st j r X o d := ⟨_, fun _ => mem_filter⟩
  have cB1 : (oc B v).card * B1.card ≤ 2*K * ∑ o ∈ oc B v, ins H st j (o+r.1) (o+r.1+B.len r.2) := by
    have e1 : ∀ d ∈ B1, (oc B v).card ≤ 2 * ((oc B v).filter fun o => Zl H B st j r X o d).card := by
      intro d hd
      obtain ⟨dN, p', q', gp, gq, hz⟩ := (hB1 d).1 hd
      have pc := pick_card (H := H) (B := B) (t := j) (v := v) {p', q', X d} (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [gp.le hL, gq.le hL, (A.gd d dN).le hL])
      have c3 := Nat.mul_le_mul_right (oc B v).card (card_le_three (a := p') (b := q') (c := X d))
      have sub : (oc B v) ⊆ ((oc B v).filter fun o => ∃ x ∈ ({p', q', X d} : Finset ℤ), o + x ∉ H.C j) ∪ ((oc B v).filter fun o => Zl H B st j r X o d) := by
        intro o ho; rw [mem_union, mem_filter, mem_filter]
        by_cases hx : ∃ x ∈ ({p', q', X d} : Finset ℤ), o + x ∉ H.C j
        · exact Or.inl ⟨ho, hx⟩
        · push Not at hx
          exact Or.inr ⟨ho, hz o ((mem_oc hB).1 ho) (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))⟩
      have := (card_le_card sub).trans (card_union_le _ _); omega
    have e2 := sum_le_sum e1
    rw [sum_const, smul_eq_mul, ← mul_sum, swap_card] at e2
    have e3 : ∑ o ∈ oc B v, (B1.filter fun d => Zl H B st j r X o d).card ≤ ∑ o ∈ oc B v, K * ins H st j (o+r.1) (o+r.1+B.len r.2) := sum_le_sum fun o ho => by
      rw [hK]; exact A.cntZ hB hL hj (A.up ((mem_oc hB).1 ho)) B1 fun d hd => ((hB1 d).1 hd).1
    rw [← mul_sum] at e3
    calc _ = B1.card * (oc B v).card := mul_comm _ _
      _ ≤ _ := e2
      _ ≤ 2 * (K * ∑ o ∈ oc B v, ins H st j (o+r.1) (o+r.1+B.len r.2)) := Nat.mul_le_mul_left _ e3
      _ = _ := by ring
  -- B2
  obtain ⟨B2, hB2⟩ : ∃ B2, B2 = (N \ A1) \ B1 := ⟨_, rfl⟩
  have B2N : B2 ⊆ N := by rw [hB2]; exact sdiff_subset.trans sdiff_subset
  obtain ⟨Z1, hZ1⟩ : ∃ Z1 : ℤ → ℤ → Prop, Z1 = fun o' d => ∃ s ∈ Ph, ((N.filter fun d => s ≤ T d).Nonempty ∧ (o'-r.1+p s ∉ H.C s ∨ o'-r.1+q s ∉ H.C s)) ∧ Gd H B L j v (p1 s o') ∧ Tie H B j v (p1 s o') (q1 s o') (X d) := ⟨_, rfl⟩
  have key : ∀ d ∈ B2, ∀ o' ∈ mis H B (T d + 1) r.2 (X d - r.1), Z1 o' d ∨ Zl H B st j r X (o'-r.1) d := by
    intro d hd o' ho'
    rw [hB2, mem_sdiff, mem_sdiff] at hd
    obtain ⟨⟨dN, nA⟩, nB⟩ := hd
    obtain ⟨t0, t1, xs, ev⟩ := A.event hB hj s1 dN ho'
    have Tj := A.T1 d dN
    have sT : st t0 ≤ T d := (s1 t0 (by omega)).trans t1
    have sP : st t0 ∈ Ph := by rw [hPh]; exact mem_image_of_mem _ (mem_range.2 (by omega))
    have ne : (N.filter fun d => st t0 ≤ T d).Nonempty := ⟨d, mem_filter.2 ⟨dN, sT⟩⟩
    have dm : d ∈ N.filter fun d => st t0 ≤ T d ∧ o' - r.1 + X d ∈ H.C (st t0) := mem_filter.2 ⟨dN, sT, xs⟩
    obtain ⟨⟨dp, hp1, hp2⟩, ⟨dq, hq1, hq2⟩, bd⟩ := hpq1 (st t0) o' ⟨d, dm⟩
    have hp1' := mem_filter.1 hp1; have hq1' := mem_filter.1 hq1
    have b := bd d dm
    have ip := A.in1 dp hp1'.1; have iq := A.in2 dq hq1'.1
    have gp := A.gd dp hp1'.1; have gq := A.gd dq hq1'.1
    rw [hp2] at ip gp; rw [hq2] at iq gq
    have cp := hp1'.2.2; have cq := hq1'.2.2
    rw [hp2] at cp; rw [hq2] at cq
    -- a tie to the ends of this copy
    have tied : Tie H B j v (p1 (st t0) o') (q1 (st t0) o') (X d) → Z1 o' d := by
      intro hT; rw [hZ1]; refine ⟨st t0, sP, ⟨ne, ?_⟩, gp, hT⟩
      by_contra hh; push Not at hh
      obtain ⟨⟨ep, he1, he2⟩, ⟨eq, he3, he4⟩, bd'⟩ := hpq (st t0) ne
      have m1 := mem_filter.1 he1; have m2 := mem_filter.1 he3
      have u1 := (bd ep (mem_filter.2 ⟨m1.1, m1.2, by rw [he2]; exact hh.1⟩)).1
      have u2 := (bd eq (mem_filter.2 ⟨m2.1, m2.2, by rw [he4]; exact hh.2⟩)).2
      have u3 := (bd' dp (mem_filter.2 ⟨hp1'.1, hp1'.2.1⟩)).1
      have u4 := (bd' dq (mem_filter.2 ⟨hq1'.1, hq1'.2.1⟩)).2
      have v1 : p (st t0) = p1 (st t0) o' := by omega
      have v2 : q (st t0) = q1 (st t0) o' := by omega
      exact nA ((hA1 d).2 ⟨dN, st t0, sP, sT, by rw [v1, v2]; exact hT⟩)
    rcases b.1.eq_or_lt with e | lp
    · exact Or.inl (tied (Or.inl e.symm))
    rcases b.2.eq_or_lt with e | lq
    · exact Or.inl (tied (Or.inr (Or.inl e)))
    have nz : ∃ o ∈ B.Occ v, o + p1 (st t0) o' ∈ H.C j ∧ o + q1 (st t0) o' ∈ H.C j ∧ o + X d ∈ H.C j ∧ ¬ Zl H B st j r X o d := by
      by_contra hn; push Not at hn
      exact nB ((hB1 d).2 ⟨dN, _, _, gp, gq, hn⟩)
    obtain ⟨o, ho, op, oq, ox, nz⟩ := nz
    have tj : t0 < j := by omega
    rcases ev _ _ lp lq ip iq cp cq o ho op oq ox with hD | ⟨c, c1, c2, hc, Y, hY, hY'⟩
    · exact Or.inl (tied (Or.inr (Or.inr ⟨t0, tj, o, ho, op, ox, hD⟩)))
    · rcases hc with hc | hc
      · exact absurd ⟨t0, tj, o+c, hc, by omega, by omega, Y, hY'⟩ nz
      · right; exact ⟨t0, tj, _, hc, by omega, by omega, Y, hY⟩
  have cZ1 : 8 * ∑ o' ∈ oc B r.2, (B2.filter fun d => Z1 o' d).card ≤ Ph.card * (2*J * L r.2) := by
    have e1 : ∀ o' ∈ oc B r.2, (B2.filter fun d => Z1 o' d).card ≤ ∑ s ∈ Ph, if ((N.filter fun d => s ≤ T d).Nonempty ∧ (o'-r.1+p s ∉ H.C s ∨ o'-r.1+q s ∉ H.C s)) then J else 0 := by
      intro o' ho'
      have sub : (B2.filter fun d => Z1 o' d) ⊆ Ph.biUnion fun s => B2.filter fun d => ((N.filter fun d => s ≤ T d).Nonempty ∧ (o'-r.1+p s ∉ H.C s ∨ o'-r.1+q s ∉ H.C s)) ∧ Gd H B L j v (p1 s o') ∧ Tie H B j v (p1 s o') (q1 s o') (X d) := by
        intro d hd; obtain ⟨h1, h2⟩ := mem_filter.1 hd; rw [hZ1] at h2; obtain ⟨s, hs, h2⟩ := h2
        exact mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨h1, h2⟩⟩
      refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun s hs => ?_))
      split_ifs with hc
      · by_cases nn : (B2.filter fun d => ((N.filter fun d => s ≤ T d).Nonempty ∧ (o'-r.1+p s ∉ H.C s ∨ o'-r.1+q s ∉ H.C s)) ∧ Gd H B L j v (p1 s o') ∧ Tie H B j v (p1 s o') (q1 s o') (X d)).Nonempty
        · obtain ⟨d, hd⟩ := nn
          rw [hJ]; exact A.tie hB hL hj (mem_filter.1 hd).2.2.1 _ ((filter_subset _ _).trans B2N) fun d hd => (mem_filter.1 hd).2.2.2
        · rw [not_nonempty_iff_eq_empty] at nn; rw [nn]; simp
      · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]; intro d _ hh; exact hc hh.1
    have e2 : ∀ s ∈ Ph, 8 * ((oc B r.2).filter fun o' => (N.filter fun d => s ≤ T d).Nonempty ∧ (o'-r.1+p s ∉ H.C s ∨ o'-r.1+q s ∉ H.C s)).card ≤ 2 * L r.2 := by
      intro s hs
      by_cases ne : (N.filter fun d => s ≤ T d).Nonempty
      · obtain ⟨⟨dp, hp1, hp2⟩, ⟨dq, hq1, hq2⟩, _⟩ := hpq s ne
        have m1 := mem_filter.1 hp1; have m2 := mem_filter.1 hq1
        have b1 := A.T2 dp m1.1 s m1.2; have b2 := A.T2 dq m2.1 s m2.2
        rw [hp2] at b1; rw [hq2] at b2
        have sub : ((oc B r.2).filter fun o' => (N.filter fun d => s ≤ T d).Nonempty ∧ (o'-r.1+p s ∉ H.C s ∨ o'-r.1+q s ∉ H.C s)) ⊆ mis H B s r.2 (p s - r.1) ∪ mis H B s r.2 (q s - r.1) := by
          intro o ho; obtain ⟨h1, _, h2⟩ := mem_filter.1 ho
          unfold mis; rw [mem_union, mem_filter, mem_filter, show o + (p s - r.1) = o-r.1+p s by ring, show o + (q s - r.1) = o-r.1+q s by ring]; tauto
        have := (card_le_card sub).trans (card_union_le _ _); omega
      · rw [filter_false_of_mem fun o _ hh => ne hh.1]; simp
    calc _ ≤ 8 * ∑ o' ∈ oc B r.2, ∑ s ∈ Ph, if ((N.filter fun d => s ≤ T d).Nonempty ∧ (o'-r.1+p s ∉ H.C s ∨ o'-r.1+q s ∉ H.C s)) then J else 0 := Nat.mul_le_mul_left _ (sum_le_sum e1)
      _ = ∑ s ∈ Ph, (8 * ((oc B r.2).filter fun o' => (N.filter fun d => s ≤ T d).Nonempty ∧ (o'-r.1+p s ∉ H.C s ∨ o'-r.1+q s ∉ H.C s)).card) * J := by
          rw [sum_comm, mul_sum]; refine sum_congr rfl fun s _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul]; ring
      _ ≤ ∑ s ∈ Ph, (2 * L r.2) * J := sum_le_sum fun s hs => Nat.mul_le_mul_right _ (e2 s hs)
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
  have cZ2 : ∑ o' ∈ oc B r.2, (B2.filter fun d => Zl H B st j r X (o'-r.1) d).card ≤ K * ∑ o' ∈ oc B r.2, ins H st j o' (o'+B.len r.2) := by
    rw [mul_sum]; refine sum_le_sum fun o' ho' => ?_
    have := A.cntZ hB hL hj (st := st) (a := o'-r.1) (by rw [sub_add_cancel]; exact (mem_oc hB).1 ho') B2 B2N
    rwa [sub_add_cancel, ← hK] at this
  refine ⟨A1.card, B1.card, B2.card, ?_, cA, cB1, ?_⟩
  · have : N ⊆ A1 ∪ B1 ∪ B2 := by
      intro d hd; rw [hB2, mem_union, mem_union, mem_sdiff, mem_sdiff]; tauto
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  · have e1 : ∀ d ∈ B2, L r.2 ≤ 8 * (((oc B r.2).filter fun o' => Z1 o' d).card + ((oc B r.2).filter fun o' => Zl H B st j r X (o'-r.1) d).card) := by
      intro d hd
      have t3 := A.T3 d (B2N hd)
      have sub : mis H B (T d + 1) r.2 (X d - r.1) ⊆ ((oc B r.2).filter fun o' => Z1 o' d) ∪ ((oc B r.2).filter fun o' => Zl H B st j r X (o'-r.1) d) := by
        intro o' ho'; have hO : o' ∈ oc B r.2 := (mem_filter.1 ho').1
        rw [mem_union, mem_filter, mem_filter]; have := key d hd o' ho'; tauto
      have := (card_le_card sub).trans (card_union_le _ _); omega
    have e2 := sum_le_sum e1
    rw [sum_const, smul_eq_mul, ← mul_sum, sum_add_distrib, ← swap_card (oc B r.2) B2 Z1, ← swap_card (oc B r.2) B2 (fun o' d => Zl H B st j r X (o'-r.1) d)] at e2
    calc _ = B2.card * L r.2 := mul_comm _ _
      _ ≤ _ := e2
      _ = 8 * ∑ o' ∈ oc B r.2, (B2.filter fun d => Z1 o' d).card + 8 * ∑ o' ∈ oc B r.2, (B2.filter fun d => Zl H B st j r X (o'-r.1) d).card := mul_add _ _ _
      _ ≤ _ := Nat.add_le_add cZ1 (Nat.mul_le_mul_left _ cZ2)
      _ = _ := by ring
end RP.Ov
