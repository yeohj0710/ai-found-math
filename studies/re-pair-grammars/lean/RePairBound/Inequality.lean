import RePairBound.Sums

/-! The main inequality. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
variable (H B) in
/-- lost offsets of the reference `r` in the rule of `v` -/
noncomputable def Los3 (L : B.V → ℕ) (j : ℕ) (k : Σ _ : B.V, ℤ × B.V) : Finset ℤ := (Icc 0 (B.len k.1)).filter fun d => ∃ o' d1 d2, Wr H B L j k.1 o' d1 d d2 ∧ ¬ Cub H j (o'+d) ∧ k.2.1 ≤ d1 ∧ d2 ≤ k.2.1 + B.len k.2.2 ∧
  ¬ (Gd H B L j k.2.2 (d1-k.2.1) ∧ Gd H B L j k.2.2 (d-k.2.1) ∧ Gd H B L j k.2.2 (d2-k.2.1))
variable {h : ℕ} (hB : Deep B h) {L : B.V → ℕ} (hL : ∀ v, L v ≤ (oc B v).card)
include hB in
lemma los_dat {j : ℕ} (hj : j ≤ R) {k : Σ _ : B.V, ℤ × B.V} (hk : k.2 ∈ B.refs k.1) : ∃ X T, Dat H B L j k.1 k.2 (Los3 H B L j k) X T := by
  have ex : ∀ d ∈ Los3 H B L j k, ∃ (x : ℤ) (t : ℕ), (∃ o' d1 d2, Wr H B L j k.1 o' d1 d d2 ∧ ¬ Cub H j (o'+d) ∧ (x = d1 ∨ x = d ∨ x = d2)) ∧ Gd H B L j k.1 x ∧ k.2.1 ≤ x ∧ x ≤ k.2.1 + B.len k.2.2 ∧
      t < j ∧ (∀ t' ≤ t, 8 * (mis H B t' k.2.2 (x - k.2.1)).card ≤ L k.2.2) ∧ L k.2.2 < 8 * (mis H B (t + 1) k.2.2 (x - k.2.1)).card := by
    intro d hd
    unfold Los3 at hd
    obtain ⟨hd0, o', d1, d2, W, nc, i1, i2, ng⟩ := mem_filter.1 hd
    have l := W.lt
    obtain ⟨x, hx, gx, nx⟩ : ∃ x, (x = d1 ∨ x = d ∨ x = d2) ∧ Gd H B L j k.1 x ∧ ¬ Gd H B L j k.2.2 (x-k.2.1) := by
      by_contra hn; push Not at hn
      exact ng ⟨hn d1 (by tauto) W.c1, hn d (by tauto) W.c0, hn d2 (by tauto) W.c2⟩
    have x1 : k.2.1 ≤ x := by omega
    have x2 : x ≤ k.2.1 + B.len k.2.2 := by omega
    have ls : ∃ t, L k.2.2 < 8 * (mis H B t k.2.2 (x - k.2.1)).card := ⟨j, by
      by_contra hh; exact nx ⟨by omega, by omega, by omega⟩⟩
    obtain ⟨t, ht⟩ : ∃ t, t = Nat.find ls := ⟨_, rfl⟩
    have t1 : L k.2.2 < 8 * (mis H B t k.2.2 (x - k.2.1)).card := ht ▸ Nat.find_spec ls
    have t2 : ∀ t' < t, 8 * (mis H B t' k.2.2 (x - k.2.1)).card ≤ L k.2.2 := fun t' h' => by
      by_contra hh; have := Nat.find_min' ls (m := t') (by omega); omega
    have t3 : t ≤ j := ht ▸ Nat.find_min' ls (by by_contra hh; exact nx ⟨by omega, by omega, by omega⟩)
    have t4 : t ≠ 0 := by rintro rfl; rw [mis_zero hB (by omega) (by omega)] at t1; omega
    refine ⟨x, t-1, ⟨o', d1, d2, W, nc, hx⟩, gx, x1, x2, by omega, fun t' h' => t2 t' (by omega), by rwa [show t-1+1 = t by omega]⟩
  choose! X T h1 h2 h3 h4 h5 h6 h7 using ex
  exact ⟨X, T, hk, h1, h2, h3, h4, h5, h6, h7⟩
variable (H B) in
/-- threshold of a variable -/
noncomputable def thr (j : ℕ) (U : B.V) : ℕ := min (2 * H.f j * ((univ.sigma B.refs).filter fun k => k.2.2 = U).card) (oc B U).card
include hB in
/-- a copy has one parent -/
lemma oc_sum {U : B.V} (hU : 0 < B.len U) : ∑ k ∈ (univ.sigma B.refs).filter (fun k => k.2.2 = U), (oc B k.1).card ≤ (oc B U).card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p => p.2 + p.1.2.1) ?_ ?_
  · rintro ⟨⟨v, r⟩, o⟩ hk
    obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hk); obtain ⟨h3, h4⟩ := mem_filter.1 h1
    simp only at h2 h4
    subst h4
    exact (mem_oc hB).2 ((B.ref v r (mem_sigma.1 h3).2).2.2.2 o ((mem_oc hB).1 h2))
  · rintro ⟨⟨v, r⟩, o⟩ hk ⟨⟨v', r'⟩, o'⟩ hk' e
    obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hk); obtain ⟨h3, h4⟩ := mem_filter.1 h1
    obtain ⟨h1', h2'⟩ := mem_sigma.1 (mem_coe.1 hk'); obtain ⟨h3', h4'⟩ := mem_filter.1 h1'
    simp only at h2 h4 h2' h4' e
    obtain ⟨rfl, rfl, rfl⟩ := hB.par v v' r r' o o' (mem_sigma.1 h3).2 (mem_sigma.1 h3').2 ((mem_oc hB).1 h2) ((mem_oc hB).1 h2') (h4.trans h4'.symm) (by rw [h4]; exact hU) e
    rfl
include hB in
lemma thr_sum {j : ℕ} {U : B.V} (hU : 0 < B.len U) : ∑ k ∈ (univ.sigma B.refs).filter (fun k => k.2.2 = U), min (2 * H.f j) (oc B k.1).card ≤ thr H B j U := by
  refine le_min ?_ ((sum_le_sum fun k _ => min_le_right _ _).trans (oc_sum hB hU))
  refine (sum_le_card_nsmul _ _ (2 * H.f j) fun k _ => min_le_left _ _).trans ?_
  rw [smul_eq_mul, mul_comm]
include hB in
/-- **the new inequality**: no term with `G ^ 2` -/
theorem prop3 (H : Run w n R) {j u M : ℕ} (hj : j < R) (hu : u ≤ j) (hM : 2 ≤ M) :
    M * H.E j ≤ M * ((G*2 + G*((Nat.log 2 n.toNat + 1)*768) + G*(6*(Nat.log 2 n.toNat + 6)*(u + (2*M*(Nat.log 2 n.toNat + 1) + 2)))) * (2*H.f j)) + 40*(Nat.log 2 n.toNat + 6)*h*H.E u := by
  obtain ⟨st, s1, s2, s3, s4⟩ := phases H (u := u) hM hj
  have hW := missed_sum H hj hu s1 s4
  have hnu := sum_nu hB H st j; have hmu := sum_mu hB H st j
  obtain ⟨W, eW⟩ : ∃ W, W = ∑ t ∈ range j, (Mis H (st t) t).card := ⟨_, rfl⟩
  rw [← eW] at hW hnu hmu
  obtain ⟨D, hD⟩ : ∃ D, D = Nat.log 2 n.toNat := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = D + 6 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ((range j).image st).card := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 2 * H.f j := ⟨_, rfl⟩
  rw [← hP, ← hD] at s3
  rw [← hD, ← hK, ← hF]
  have hL : ∀ v, thr H B j v ≤ (oc B v).card := fun v => min_le_right _ _
  obtain ⟨S, hS⟩ : ∃ S, S = univ.sigma B.refs := ⟨_, rfl⟩
  have cS : S.card ≤ G := by rw [hS, card_sigma]; exact B.totr
  obtain ⟨m, hm⟩ : ∃ m : (Σ _ : B.V, ℤ × B.V) → ℕ, m = fun k => min F (oc B k.1).card := ⟨_, rfl⟩
  obtain ⟨nu, hn⟩ : ∃ nu : B.V → ℕ, nu = fun U => ∑ o ∈ oc B U, ins H st j o (o+B.len U) := ⟨_, rfl⟩
  obtain ⟨mu, hu'⟩ : ∃ mu : (Σ _ : B.V, ℤ × B.V) → ℕ, mu = fun k => ∑ o ∈ oc B k.1, ins H st j (o+k.2.1) (o+k.2.1+B.len k.2.2) := ⟨_, rfl⟩
  have hnu : ∑ U : B.V, nu U ≤ h * W := by rw [hn]; exact hnu
  have hmu : ∑ k ∈ S, mu k ≤ h * W := by rw [hS, hu']; exact hmu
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
      rw [hS, hm, hF]; exact thr_sum hB (by omega)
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
  obtain ⟨Q1, h1⟩ : ∃ Q : Finset ℤ, ∀ b, b ∈ Q ↔ b ∈ H.I j ∧ ∃ v o d1 d d2, b = o + d ∧ Wr H B (thr H B j) j v o d1 d d2 ∧ ∃ q ∈ B.joins v, d1 < q ∧ q < d2 := ⟨_, fun _ => mem_filter⟩
  obtain ⟨Q2, h2⟩ : ∃ Q : Finset ℤ, ∀ b, b ∈ Q ↔ b ∈ H.I j ∧ Cub H j b := ⟨_, fun _ => mem_filter⟩
  have c1 : Q1.card ≤ (G*2) * F := by rw [hF]; exact join_bd hB hL hj Q1 fun b hb => ((h1 b).1 hb).2
  have c2 : Q2.card ≤ G*((D+1)*768) * F := by rw [hF, hD]; exact cube_bd B hj Q2 fun b hb => ((h2 b).1 hb).2
  obtain ⟨Q3, h3⟩ : ∃ Q : (Σ _ : B.V, ℤ × B.V) → ℤ → Finset ℤ, ∀ k d b, b ∈ Q k d ↔ b ∈ H.I j ∧ ∃ o d1 d2, b = o + d ∧ Wr H B (thr H B j) j k.1 o d1 d d2 := ⟨_, fun _ _ _ => mem_filter⟩
  have cov : H.I j ⊆ Q1 ∪ Q2 ∪ S.biUnion fun k => (Los3 H B (thr H B j) j k).biUnion fun d => Q3 k d := by
    intro b hb
    rw [mem_union, mem_union]
    by_cases cb : Cub H j b
    · left; right; exact (h2 b).2 ⟨hb, cb⟩
    obtain ⟨v, o, d1, d, d2, e, V, hq | ⟨r, hr, r1, r2, nc⟩⟩ := desc hB (L := thr H B j) hj.le hb
    · left; left; exact (h1 b).2 ⟨hb, v, o, d1, d, d2, e, V, hq⟩
    · right
      refine mem_biUnion.2 ⟨⟨v, r⟩, by rw [hS]; exact mem_sigma.2 ⟨mem_univ _, hr⟩, mem_biUnion.2 ⟨d, ?_, (h3 _ _ _).2 ⟨hb, o, d1, d2, e, V⟩⟩⟩
      unfold Los3
      exact mem_filter.2 ⟨mem_Icc.2 ⟨V.c0.1, V.c0.2.1⟩, o, d1, d2, V, by rwa [← e], r1, r2, nc⟩
  have c3 : (S.biUnion fun k => (Los3 H B (thr H B j) j k).biUnion fun d => Q3 k d).card ≤ ∑ k ∈ S, m k * (Los3 H B (thr H B j) j k).card := by
    refine card_biUnion_le.trans (sum_le_sum fun k _ => card_biUnion_le.trans ?_)
    rw [mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun d _ => ?_
    rw [hm, hF]
    exact off_bd hB hL hj k.1 d (Q3 k d) fun b hb => ((h3 k d b).1 hb).2
  have tot : H.E j ≤ (G*2)*F + G*((D+1)*768)*F + (G*(F*(P*(2*K))) + 4*K*(h*W) + (G*(F*(P*(4*K))) + 16*K*(h*W))) := by
    rw [← H.card_I hj.le]
    exact (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add c1 c2)) (c3.trans sl)))
  calc M * H.E j ≤ M * ((G*2)*F + G*((D+1)*768)*F + (G*(F*(P*(2*K))) + 4*K*(h*W) + (G*(F*(P*(4*K))) + 16*K*(h*W)))) := Nat.mul_le_mul_left _ tot
    _ = M * ((G*2 + G*((D+1)*768) + G*(6*K*P)) * F) + 20*K*h*(M*W) := by ring
    _ ≤ M * ((G*2 + G*((D+1)*768) + G*(6*K*(u + (2*M*(D+1)+2)))) * F) + 20*K*h*(2*H.E u) := by gcongr
    _ = _ := by ring
end RP
