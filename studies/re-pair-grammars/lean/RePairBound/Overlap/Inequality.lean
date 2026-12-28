import RePairBound.Overlap.Losses

/-! Phases, sums of missed cuts and the main inequality. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP.Ov
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ}
/-- levels of the counts, also monotone -/
lemma levels3 (H : Run w n R) {M : ℕ} (hM : 2 ≤ M) : ∃ lev : ℕ → ℕ, (∀ t < R, lev t < 2*M*(Nat.log 2 n.toNat + 1) + 2) ∧ (∀ s < R, ∀ t < R, lev s = lev t → M * H.q s ≤ (M+1) * H.q t) ∧ ∀ s t, s ≤ t → t < R → lev t ≤ lev s := by
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨c, hc⟩ : ∃ c, c = Real.log (1+1/M) := ⟨_, rfl⟩
  have cl : 1/(2*M:ℝ) ≤ c := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1+1/M by positivity)
    rw [← hc] at h1
    have h2 : 1 - (1+1/(M:ℝ))⁻¹ = 1/(M+1) := by field_simp; ring
    rw [h2] at h1
    refine le_trans ?_ h1
    have : (2:ℝ) ≤ M := by exact_mod_cast hM
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) cl
  have fp : ∀ t < R, (1:ℝ) ≤ H.q t := fun t ht => by exact_mod_cast (H.pos t ht).trans (H.f_le_q ht)
  refine ⟨fun t => ⌊Real.log (H.q t) / c⌋₊, fun t ht => ?_, fun s hs t ht h => ?_, fun s t hst ht => Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log (by have := fp t ht; linarith) (by exact_mod_cast q_anti hst ht)) c0.le)⟩
  · have hn := H.n1
    have fn : H.q t ≤ n.toNat := by
      have h1 := H.q_le_E ht.le
      have h2 := H.sum_f (Nat.zero_le t) ht.le
      have h3 : H.E 0 ≤ n.toNat := by unfold Run.E; rw [H.C0, Int.card_Icc]; omega
      omega
    have l1 : Real.log (H.q t) ≤ Nat.log 2 n.toNat + 1 := by
      have a1 : (H.q t : ℝ) ≤ 2^(Nat.log 2 n.toNat + 1) := by exact_mod_cast fn.trans (Nat.lt_pow_succ_log_self (by norm_num) _).le
      have a2 := Real.log_le_log (by have := fp t ht; linarith) a1
      rw [Real.log_pow] at a2
      have a3 := Real.log_two_lt_d9
      push_cast at a2
      have : (0:ℝ) ≤ Nat.log 2 n.toNat + 1 := by positivity
      nlinarith
    have l2 : Real.log (H.q t) / c ≤ 2*M*(Nat.log 2 n.toNat + 1) := by
      rw [div_le_iff₀ c0]
      have : (1:ℝ) ≤ 2*M*c := by rw [div_le_iff₀ (by positivity)] at cl; linarith
      have : (0:ℝ) ≤ Nat.log 2 n.toNat + 1 := by positivity
      nlinarith
    have l3 := Nat.floor_le (Real.log_nonneg (fp t ht) |> fun h => div_nonneg h c0.le)
    have : ((⌊Real.log (H.q t) / c⌋₊ : ℕ) : ℝ) ≤ ((2*M*(Nat.log 2 n.toNat + 1) : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_le.1 this
    show ⌊Real.log (H.q t) / c⌋₊ < _; omega
  · have h' : ⌊Real.log (H.q s) / c⌋₊ = ⌊Real.log (H.q t) / c⌋₊ := h
    have a1 := Nat.lt_floor_add_one (Real.log (H.q s) / c)
    have a2 := Nat.floor_le (div_nonneg (Real.log_nonneg (fp t ht)) c0.le)
    rw [h'] at a1
    have a3 : Real.log (H.q s) / c < Real.log (H.q t) / c + 1 := by linarith
    have a4 : Real.log (H.q s) < Real.log (H.q t) + c := by
      have := mul_lt_mul_of_pos_right a3 c0; rwa [add_mul, div_mul_cancel₀ _ c0.ne', div_mul_cancel₀ _ c0.ne', one_mul] at this
    have p1 := fp s hs; have p2 := fp t ht
    rw [hc, ← Real.log_mul (by linarith) (by positivity)] at a4
    have a5 := (Real.log_lt_log_iff (by linarith) (by positivity)).1 a4
    have : (M:ℝ) * H.q s ≤ (M+1) * H.q t := by
      have := mul_lt_mul_of_pos_left a5 M0
      have e : (M:ℝ) * (H.q t * (1+1/M)) = (M+1)*H.q t := by field_simp
      linarith
    exact_mod_cast this
/-- phases in which the count changes little -/
lemma phases (H : Run w n R) {M u j : ℕ} (hM : 2 ≤ M) (hj : j < R) : ∃ st : ℕ → ℕ, (∀ t < j, st t ≤ t) ∧ (∀ t < j, ∀ t', st t ≤ t' → t' ≤ t → st t' = st t) ∧
    ((range j).image st).card ≤ u + (2*M*(Nat.log 2 n.toNat + 1) + 2) ∧ ∀ t < j, (t < u → st t = t) ∧ (u ≤ t → M * H.q (st t) ≤ (M+1) * H.q t) := by
  obtain ⟨lev, lv1, lv2, lv3⟩ := levels3 H hM
  have ex : ∀ l, ∃ g, (∃ s, u ≤ s ∧ lev s = l) → u ≤ g ∧ lev g = l ∧ ∀ s, u ≤ s → lev s = l → g ≤ s := by
    intro l
    by_cases h : ∃ s, u ≤ s ∧ lev s = l
    · exact ⟨Nat.find h, fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun s h1 h2 => Nat.find_min' h ⟨h1, h2⟩⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using ex
  have e1 : ∀ t, t < u → (if t < u then t else g (lev t)) = t := fun t h => if_pos h
  have e2 : ∀ t, u ≤ t → (if t < u then t else g (lev t)) = g (lev t) := fun t h => if_neg (by omega)
  refine ⟨fun t => if t < u then t else g (lev t), fun t ht => ?_, fun t ht t' h1 h2 => ?_, ?_, fun t ht => ⟨e1 t, fun h => ?_⟩⟩
  · show (if t < u then t else g (lev t)) ≤ t
    rcases lt_or_ge t u with h | h
    · rw [e1 t h]
    · rw [e2 t h]; exact (hg (lev t) ⟨t, h, rfl⟩).2.2 t h rfl
  · show (if t' < u then t' else g (lev t')) = (if t < u then t else g (lev t))
    have h1 : (if t < u then t else g (lev t)) ≤ t' := h1
    rcases lt_or_ge t u with h | h
    · rw [e1 t h] at h1 ⊢; rw [show t' = t by omega, e1 t h]
    · rw [e2 t h] at h1 ⊢
      obtain ⟨g1, g2, g3⟩ := hg (lev t) ⟨t, h, rfl⟩
      rw [e2 t' (by omega)]
      have := lv3 _ _ h1 (by omega); have := lv3 _ _ h2 (by omega)
      rw [show lev t' = lev t by omega]
  · have : ((range j).image fun t => if t < u then t else g (lev t)) ⊆ range u ∪ (range (2*M*(Nat.log 2 n.toNat + 1) + 2)).image g := by
      intro x hx; obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      have ht := mem_range.1 ht
      show (if t < u then t else g (lev t)) ∈ _
      rw [mem_union, mem_range]
      rcases lt_or_ge t u with h | h
      · rw [e1 t h]; exact Or.inl h
      · rw [e2 t h]; exact Or.inr (mem_image_of_mem _ (mem_range.2 (lv1 t (by omega))))
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add (card_range u).le (card_image_le.trans (card_range _).le)))
  · show M * H.q (if t < u then t else g (lev t)) ≤ _
    rw [e2 t h]
    obtain ⟨g1, g2, g3⟩ := hg (lev t) ⟨t, h, rfl⟩
    have := g3 t h rfl
    exact lv2 _ (by omega) t (by omega) g2
variable {H : Run w n R} {B : Hier w n G}
/-- all missed cuts -/
lemma missed_sum (H : Run w n R) {M u j : ℕ} (hj : j < R) (hu : u ≤ j) {st : ℕ → ℕ} (s1 : ∀ t < j, st t ≤ t) (s4 : ∀ t < j, (t < u → st t = t) ∧ (u ≤ t → M * H.q (st t) ≤ (M+1) * H.q t)) :
    M * ∑ t ∈ range j, (Mi H (st t) t).card ≤ 2 * H.E u := by
  have h1 : ∀ t ∈ range j, M * (Mi H (st t) t).card ≤ if u ≤ t then 2 * H.f t else 0 := by
    intro t ht; have ht := mem_range.1 ht
    have m := mi_card (H := H) (s1 t ht) (by omega)
    have q2 := H.q_le (t := t) (by omega)
    obtain ⟨a, b⟩ := s4 t ht
    split_ifs with h
    · have := b h; have := Nat.mul_le_mul_left M m; nlinarith
    · rw [a (by omega)] at m; rw [show (Mi H (st t) t).card = 0 by rw [a (by omega)]; omega]; simp
  rw [mul_sum]
  refine (sum_le_sum h1).trans ?_
  rw [← sum_filter]
  have : (range j).filter (fun t => u ≤ t) = Ico u j := by ext t; rw [mem_filter, mem_range, mem_Ico]; tauto
  rw [this, ← mul_sum]
  have := H.sum_f hu hj.le; omega
variable {h : ℕ} (hB : Deep B h)
include hB in
lemma sum_nu (H : Run w n R) (st : ℕ → ℕ) (j : ℕ) : ∑ U : B.V, ∑ o ∈ oc B U, ins H st j o (o+B.len U) ≤ h * ∑ t ∈ range j, (Mi H (st t) t).card := by
  unfold ins
  rw [sum_sigma', sum_comm, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have := swap_card' (univ.sigma (oc B)) (Mi H (st t) t) (fun k z => k.2 < z ∧ z < k.2 + B.len k.1)
  rw [this, mul_comm]
  exact sum_le_card_nsmul _ _ _ fun z _ => hB.dep z _ fun k hk => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hk; exact ⟨(mem_oc hB).1 (mem_sigma.1 h1).2, h2⟩
include hB in
lemma sum_mu (H : Run w n R) (st : ℕ → ℕ) (j : ℕ) : ∑ k ∈ univ.sigma B.refs, ∑ o ∈ oc B k.1, ins H st j (o+k.2.1) (o+k.2.1+B.len k.2.2) ≤ h * ∑ t ∈ range j, (Mi H (st t) t).card := by
  unfold ins
  rw [sum_sigma', sum_comm, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have := swap_card' ((univ.sigma B.refs).sigma fun k => oc B k.1) (Mi H (st t) t) (fun k z => k.2+k.1.2.1 < z ∧ z < k.2+k.1.2.1 + B.len k.1.2.2)
  rw [this, mul_comm]
  refine sum_le_card_nsmul _ _ _ fun z _ => ?_
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ((univ.sigma B.refs).sigma fun k => oc B k.1).filter fun k => k.2+k.1.2.1 < z ∧ z < k.2+k.1.2.1 + B.len k.1.2.2 := ⟨_, rfl⟩
  rw [← hQ]
  have mQ : ∀ k ∈ Q, k.1.2 ∈ B.refs k.1.1 ∧ k.2 ∈ B.Occ k.1.1 ∧ k.2+k.1.2.1 < z ∧ z < k.2+k.1.2.1 + B.len k.1.2.2 := by
    intro k hk; rw [hQ] at hk; obtain ⟨h1, h2⟩ := mem_filter.1 hk
    obtain ⟨h3, h4⟩ := mem_sigma.1 h1
    exact ⟨(mem_sigma.1 h3).2, (mem_oc hB).1 h4, h2⟩
  have inj : Set.InjOn (fun k : (Σ _ : (Σ v : B.V, ℤ × B.V), ℤ) => (⟨k.1.2.2, k.2+k.1.2.1⟩ : Σ _ : B.V, ℤ)) Q := by
    rintro ⟨⟨v, r⟩, o⟩ hk ⟨⟨v', r'⟩, o'⟩ hk' e
    obtain ⟨a1, a2, a3, a4⟩ := mQ _ hk; obtain ⟨b1, b2, b3, b4⟩ := mQ _ hk'
    simp only [Sigma.mk.injEq, heq_eq_eq] at e a1 a2 a3 a4 b1 b2 b3 b4
    obtain ⟨rfl, rfl, rfl⟩ := hB.par v v' r r' o o' a1 b1 a2 b2 e.1 (by omega) e.2
    rfl
  rw [← card_image_of_injOn inj]
  refine hB.dep z _ fun k hk => ?_
  obtain ⟨k', hk', rfl⟩ := mem_image.1 hk
  obtain ⟨a1, a2, a3⟩ := mQ k' hk'
  exact ⟨(B.ref _ _ a1).2.2.2 _ a2, a3⟩
variable (H B) in
/-- lost offsets of the reference `r` in the rule of `v` -/
noncomputable def Los3 (L : B.V → ℕ) (j : ℕ) (k : Σ _ : B.V, ℤ × B.V) : Finset ℤ := (Icc 0 (B.len k.1)).filter fun d => ∃ o' d1 d2, Wr H B L j k.1 o' d1 d d2 ∧ ¬ Cub H j (o'+d) ∧ k.2.1 ≤ d1 ∧ d2 ≤ k.2.1 + B.len k.2.2 ∧
  ¬ (Gd H B L j k.2.2 (d1-k.2.1) ∧ Gd H B L j k.2.2 (d-k.2.1) ∧ Gd H B L j k.2.2 (d2-k.2.1))
variable {L : B.V → ℕ} (hL : ∀ v, L v ≤ (oc B v).card)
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
lemma thr_sum {j : ℕ} {U : B.V} (hU : 0 < B.len U) : ∑ k ∈ (univ.sigma B.refs).filter (fun k => k.2.2 = U), min (2 * H.f j) (oc B k.1).card ≤ thr H B j U := by
  refine le_min ?_ ((sum_le_sum fun k _ => min_le_right _ _).trans (oc_sum hB hU))
  refine (sum_le_card_nsmul _ _ (2 * H.f j) fun k _ => min_le_left _ _).trans ?_
  rw [smul_eq_mul, mul_comm]
include hB in
/-- **the new inequality**: no term with `G ^ 2` -/
theorem prop3 (H : Run w n R) {j u M : ℕ} (hj : j < R) (hu : u ≤ j) (hM : 2 ≤ M) :
    M * H.E j ≤ M * ((G*2 + G*((Nat.log 2 n.toNat + 1)*768) + G*(3*((Nat.log 2 n.toNat + 3)*(Nat.log 2 n.toNat + 6))*(u + (2*M*(Nat.log 2 n.toNat + 1) + 2)))) * (2*H.f j)) + 20*(Nat.log 2 n.toNat + 6)*h*H.E u := by
  obtain ⟨st, s1, s2, s3, s4⟩ := phases H (u := u) hM hj
  have hW := missed_sum H hj hu s1 s4
  have hnu := sum_nu hB H st j; have hmu := sum_mu hB H st j
  obtain ⟨W, eW⟩ : ∃ W, W = ∑ t ∈ range j, (Mi H (st t) t).card := ⟨_, rfl⟩
  rw [← eW] at hW hnu hmu
  obtain ⟨D, hD⟩ : ∃ D, D = Nat.log 2 n.toNat := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = D + 6 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (D + 3) * K := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ((range j).image st).card := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 2 * H.f j := ⟨_, rfl⟩
  rw [← hP, ← hD] at s3
  rw [← hD, ← hK, ← hJ, ← hF]
  have hL : ∀ v, thr H B j v ≤ (oc B v).card := fun v => min_le_right _ _
  obtain ⟨S, hS⟩ : ∃ S, S = univ.sigma B.refs := ⟨_, rfl⟩
  have cS : S.card ≤ G := by rw [hS, card_sigma]; exact B.totr
  obtain ⟨m, hm⟩ : ∃ m : (Σ _ : B.V, ℤ × B.V) → ℕ, m = fun k => min F (oc B k.1).card := ⟨_, rfl⟩
  obtain ⟨nu, hn⟩ : ∃ nu : B.V → ℕ, nu = fun U => ∑ o ∈ oc B U, ins H st j o (o+B.len U) := ⟨_, rfl⟩
  obtain ⟨mu, hu'⟩ : ∃ mu : (Σ _ : B.V, ℤ × B.V) → ℕ, mu = fun k => ∑ o ∈ oc B k.1, ins H st j (o+k.2.1) (o+k.2.1+B.len k.2.2) := ⟨_, rfl⟩
  have hnu : ∑ U : B.V, nu U ≤ h * W := by rw [hn]; exact hnu
  have hmu : ∑ k ∈ S, mu k ≤ h * W := by rw [hS, hu']; exact hmu
  have kb : ∀ k ∈ S, ∃ b, m k * (Los3 H B (thr H B j) j k).card ≤ F*(P*J) + 2*K*mu k + m k*b ∧ thr H B j k.2.2 * b ≤ P*(2*J*thr H B j k.2.2) + 8*K*nu k.2.2 ∧ (B.len k.2.2 ≤ 0 → b = 0) := by
    intro k hk
    rw [hS] at hk
    by_cases h0 : B.len k.2.2 ≤ 0
    · refine ⟨0, ?_, by simp, fun _ => rfl⟩
      have : Los3 H B (thr H B j) j k = ∅ := by
        unfold Los3; rw [filter_eq_empty_iff]; rintro d _ ⟨o', d1, d2, W, _, i1, i2, _⟩; have := W.lt; omega
      rw [this]; simp
    · obtain ⟨X, T, A⟩ := los_dat hB (L := thr H B j) hj.le (mem_sigma.1 hk).2
      obtain ⟨a, b1, b2, c0, c1, c2, c3⟩ := A.bound hB hL hj.le s1
      rw [← hD, ← hK, ← hJ, ← hP] at c1 c3; rw [← hD, ← hK] at c2
      refine ⟨b2, ?_, by rw [hn]; exact c3, fun h' => absurd h' h0⟩
      have m1 : m k ≤ F := by rw [hm]; exact min_le_left _ _
      have m2 : m k ≤ (oc B k.1).card := by rw [hm]; exact min_le_right _ _
      calc m k * (Los3 H B (thr H B j) j k).card ≤ m k * (a + b1 + b2) := Nat.mul_le_mul_left _ c0
        _ = m k * a + m k * b1 + m k * b2 := by ring
        _ ≤ F*(P*J) + 2*K*mu k + m k*b2 := Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul m1 c1) ((Nat.mul_le_mul_right _ m2).trans (by rw [hu']; exact c2))) _
  haveI ii : Nonempty ℕ := ⟨0⟩
  choose! b2 k1 k2 k3 using kb
  -- the last class, child by child
  have perU : ∀ U : B.V, ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * b2 k ≤ ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * (P*(2*J)) + 8*K*nu U := by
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
        _ ≤ ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * (P*(2*J*thr H B j U) + 8*K*nu U) := sum_le_sum fun k hk => Nat.mul_le_mul_left _ (by
            obtain ⟨h1, h2⟩ := mem_filter.1 hk; have := k2 k h1; rwa [h2] at this)
        _ = thr H B j U * ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * (P*(2*J)) + (∑ k ∈ S.filter (fun k => k.2.2 = U), m k) * (8*K*nu U) := by
            rw [mul_sum, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
        _ ≤ thr H B j U * ∑ k ∈ S.filter (fun k => k.2.2 = U), m k * (P*(2*J)) + thr H B j U * (8*K*nu U) := Nat.add_le_add_left (Nat.mul_le_mul_right _ ts) _
        _ = _ := by ring
  have sb : ∑ k ∈ S, m k * b2 k ≤ G*(F*(P*(2*J))) + 8*K*(h*W) := by
    rw [← sum_fiberwise S (fun k => k.2.2) (fun k => m k * b2 k)]
    refine (sum_le_sum fun U _ => perU U).trans ?_
    rw [sum_add_distrib, sum_fiberwise S (fun k => k.2.2) (fun k => m k * (P*(2*J))), ← mul_sum]
    refine Nat.add_le_add ((sum_le_card_nsmul _ _ (F*(P*(2*J))) fun k _ => Nat.mul_le_mul_right _ (by rw [hm]; exact min_le_left _ _)).trans ?_) (Nat.mul_le_mul_left _ hnu)
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ cS
  have sl : ∑ k ∈ S, m k * (Los3 H B (thr H B j) j k).card ≤ G*(F*(P*J)) + 2*K*(h*W) + (G*(F*(P*(2*J))) + 8*K*(h*W)) := by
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
  have tot : H.E j ≤ (G*2)*F + G*((D+1)*768)*F + (G*(F*(P*J)) + 2*K*(h*W) + (G*(F*(P*(2*J))) + 8*K*(h*W))) := by
    rw [← H.card_I hj.le]
    exact (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add c1 c2)) (c3.trans sl)))
  calc M * H.E j ≤ M * ((G*2)*F + G*((D+1)*768)*F + (G*(F*(P*J)) + 2*K*(h*W) + (G*(F*(P*(2*J))) + 8*K*(h*W)))) := Nat.mul_le_mul_left _ tot
    _ = M * ((G*2 + G*((D+1)*768) + G*(3*J*P)) * F) + 10*K*h*(M*W) := by ring
    _ ≤ M * ((G*2 + G*((D+1)*768) + G*(3*J*(u + (2*M*(D+1)+2)))) * F) + 10*K*h*(2*H.E u) := by gcongr
    _ = _ := by ring
end RP.Ov
