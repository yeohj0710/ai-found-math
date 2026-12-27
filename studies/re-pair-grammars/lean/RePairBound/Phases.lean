import RePairBound.Types

/-! Proposition 6. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ}
/-- levels of the counts: `lev s = lev t` gives nearly equal counts and there are few levels -/
lemma levels (H : Run w n R) {M : ℕ} (hM : 2 ≤ M) : ∃ lev : ℕ → ℕ, (∀ t < R, lev t < 2*M*(Nat.log 2 n.toNat + 1) + 2) ∧ ∀ s < R, ∀ t < R, lev s = lev t → M * H.f s ≤ (M+1) * H.f t := by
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
  have fp : ∀ t < R, (1:ℝ) ≤ H.f t := fun t ht => by exact_mod_cast H.pos t ht
  refine ⟨fun t => ⌊Real.log (H.f t) / c⌋₊, fun t ht => ?_, fun s hs t ht h => ?_⟩
  · have hn := H.n1
    have fn : H.f t ≤ n.toNat := by
      have h1 := H.E_step ht
      have h2 := H.sum_f (Nat.zero_le t) ht.le
      have h3 : H.E 0 ≤ n.toNat := by unfold Run.E; rw [H.C0, Int.card_Icc]; omega
      omega
    have l1 : Real.log (H.f t) ≤ Nat.log 2 n.toNat + 1 := by
      have a1 : (H.f t : ℝ) ≤ 2^(Nat.log 2 n.toNat + 1) := by exact_mod_cast fn.trans (Nat.lt_pow_succ_log_self (by norm_num) _).le
      have a2 := Real.log_le_log (by have := fp t ht; linarith) a1
      rw [Real.log_pow] at a2
      have a3 := Real.log_two_lt_d9
      push_cast at a2
      have : (0:ℝ) ≤ Nat.log 2 n.toNat + 1 := by positivity
      nlinarith
    have l2 : Real.log (H.f t) / c ≤ 2*M*(Nat.log 2 n.toNat + 1) := by
      rw [div_le_iff₀ c0]
      have : (1:ℝ) ≤ 2*M*c := by rw [div_le_iff₀ (by positivity)] at cl; linarith
      have : (0:ℝ) ≤ Nat.log 2 n.toNat + 1 := by positivity
      nlinarith
    have l3 := Nat.floor_le (Real.log_nonneg (fp t ht) |> fun h => div_nonneg h c0.le)
    have : ((⌊Real.log (H.f t) / c⌋₊ : ℕ) : ℝ) ≤ ((2*M*(Nat.log 2 n.toNat + 1) : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_le.1 this
    show ⌊Real.log (H.f t) / c⌋₊ < _; omega
  · have h' : ⌊Real.log (H.f s) / c⌋₊ = ⌊Real.log (H.f t) / c⌋₊ := h
    have a1 := Nat.lt_floor_add_one (Real.log (H.f s) / c)
    have a2 := Nat.floor_le (div_nonneg (Real.log_nonneg (fp t ht)) c0.le)
    rw [h'] at a1
    have a3 : Real.log (H.f s) / c < Real.log (H.f t) / c + 1 := by linarith
    have a4 : Real.log (H.f s) < Real.log (H.f t) + c := by
      have := mul_lt_mul_of_pos_right a3 c0; rwa [add_mul, div_mul_cancel₀ _ c0.ne', div_mul_cancel₀ _ c0.ne', one_mul] at this
    have p1 := fp s hs; have p2 := fp t ht
    rw [hc, ← Real.log_mul (by linarith) (by positivity)] at a4
    have a5 := (Real.log_lt_log_iff (by linarith) (by positivity)).1 a4
    have : (M:ℝ) * H.f s ≤ (M+1) * H.f t := by
      have := mul_lt_mul_of_pos_left a5 M0
      have e : (M:ℝ) * (H.f t * (1+1/M)) = (M+1)*H.f t := by field_simp
      linarith
    exact_mod_cast this
/-- **Proposition 6**, with `ε = 1/M` and explicit constants. -/
theorem prop6 (H : Run w n R) (B : Hier w n G) {j u M : ℕ} (hj : j < R) (hu : u ≤ j) (hM : 2 ≤ M) :
    M * H.E j ≤ M * ((G*2 + G*((u + G*(Nat.log 2 n.toNat+1)*1536 + (2*M*(Nat.log 2 n.toNat + 1) + 2) + 1)*2) + G*(Nat.log 2 n.toNat+1)*1536*G*(Nat.log 2 n.toNat + 3)) * (2*H.f j)) + 2 * H.E u := by
  obtain ⟨S, hS⟩ : ∃ S, S = (range R).filter (Special H) := ⟨_, rfl⟩
  have cS := special_count H B; rw [← hS] at cS
  have mS : ∀ t < R, (t ∈ S ↔ Special H t) := fun t ht => by rw [hS, mem_filter, mem_range]; exact and_iff_right ht
  obtain ⟨D, hD⟩ : ∃ D, D = Nat.log 2 n.toNat := ⟨_, rfl⟩
  obtain ⟨lev, lv1, lv2⟩ := levels H hM
  rw [← hD] at cS lv1 ⊢
  -- starts of the phases
  have exs : ∀ l, ∃ s, ∀ t, u ≤ t → t < j → lev t = l → u ≤ s ∧ s ≤ t ∧ lev s = l := by
    intro l
    by_cases h : ∃ t, u ≤ t ∧ t < j ∧ lev t = l
    · refine ⟨Nat.find h, fun t h1 h2 h3 => ⟨(Nat.find_spec h).1, Nat.find_min' h ⟨h1, h2, h3⟩, (Nat.find_spec h).2.2⟩⟩
    · exact ⟨0, fun t h1 h2 h3 => absurd ⟨t, h1, h2, h3⟩ h⟩
  choose st hst using exs
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = ((range u ∪ S ∪ (range (2*M*(D+1)+2)).image st) ∪ {j}).filter fun s => s ≤ j := ⟨_, rfl⟩
  have cT : T.card ≤ u + G*(D+1)*1536 + (2*M*(D+1)+2) + 1 := by
    rw [hT]
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_range u).le cS)) (card_image_le.trans (card_range _).le))) (card_singleton j).le))
  have mT : ∀ s, s ∈ T ↔ (((s < u ∨ s ∈ S) ∨ ∃ l < 2*M*(D+1)+2, st l = s) ∨ s = j) ∧ s ≤ j := by
    intro s; rw [hT, mem_filter, mem_union, mem_union, mem_union, mem_range, mem_image, mem_singleton]; simp only [mem_range]
  -- four classes
  obtain ⟨Q1, h1⟩ : ∃ Q, Q = (H.I j).filter fun b => ∃ v o d1 d d2, b = o + d ∧ Win H B j v o d1 d d2 ∧ ∃ q ∈ B.joins v, d1 < q ∧ q < d2 := ⟨_, rfl⟩
  obtain ⟨Q2, h2⟩ : ∃ Q, Q = (H.I j).filter fun b => ∃ v, ∃ r ∈ B.refs v, ∃ s ∈ T, ∃ o d1 d d2, b = o + d ∧ Win H B j v o d1 d d2 ∧ r.1 ≤ d1 ∧ d2 ≤ r.1 + B.len r.2 ∧ d-r.1 ∈ Com H B s r.2 ∧ (d1-r.1 ∉ Com H B s r.2 ∨ d2-r.1 ∉ Com H B s r.2) := ⟨_, rfl⟩
  obtain ⟨Q3, h3⟩ : ∃ Q, Q = (H.I j).filter fun b => ∃ k : ℕ × (Σ v : B.V, ℤ × B.V), k ∈ S ×ˢ (univ.sigma B.refs) ∧ k.1 < j ∧ ∃ o d1 d d2, b = o + d ∧ Los H B j k.1 k.1 k.2.1 k.2.2 o d1 d d2 := ⟨_, rfl⟩
  obtain ⟨Q4, h4⟩ : ∃ Q : ℕ → Finset ℤ, Q = fun t => (H.I j).filter fun b => t ∉ S ∧ Inn H B j (st (lev t)) t b := ⟨_, rfl⟩
  have c1 : Q1.card ≤ (G*2) * (2*H.f j) := join_bound (B := B) hj Q1 fun b hb => by rw [h1] at hb; exact (mem_filter.1 hb).2
  have c2 : Q2.card ≤ (G*(T.card*2)) * (2*H.f j) := end_bound (B := B) hj T (fun s hs => ((mT s).1 hs).2) Q2 fun b hb => by rw [h2] at hb; exact (mem_filter.1 hb).2
  have c3 : Q3.card ≤ (G*(D+1)*1536*G) * ((D+3) * (2*H.f j)) := by
    have : ∀ b ∈ Q3, ∃ k : ℕ × (Σ v : B.V, ℤ × B.V), k ∈ S ×ˢ (univ.sigma B.refs) ∧ k.1 < j ∧ ∃ o d1 d d2, b = o + d ∧ Los H B j k.1 k.1 k.2.1 k.2.2 o d1 d d2 := fun b hb => by rw [h3] at hb; exact (mem_filter.1 hb).2
    haveI ii : Nonempty (ℕ × (Σ v : B.V, ℤ × B.V)) := ⟨⟨0, B.root, 0, B.root⟩⟩
    choose! k hk hk2 using this
    refine (card_fib Q3 _ k _ hk fun x hx Q' hQ' hx' => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · by_cases ne : Q'.Nonempty
      · obtain ⟨b0, hb0⟩ := ne
        have g := (hk2 b0 (hQ' hb0)).1; rw [hx' b0 hb0] at g
        have := special_types (B := B) g hj x.2.1 x.2.2 (mem_sigma.1 (mem_product.1 hx).2).2 Q' fun b hb => by have := (hk2 b (hQ' hb)).2; rwa [hx' b hb] at this
        rwa [← hD] at this
      · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
    · rw [card_product, card_sigma]; exact Nat.mul_le_mul cS B.totr
  have c4 : ∀ t ∈ Ico u j, M * (Q4 t).card ≤ 2 * H.f t := by
    intro t ht
    obtain ⟨t1, t2⟩ := mem_Ico.1 ht
    obtain ⟨s1, s2, s3⟩ := hst (lev t) t t1 t2 rfl
    by_cases sp : t ∈ S
    · have : Q4 t = ∅ := by rw [h4]; simp only [filter_eq_empty_iff]; intro b _ h; exact h.1 sp
      rw [this]; simp
    have l := lv2 _ (by omega) t (by omega) s3
    have fp : 1 ≤ H.f t := H.pos t (by omega)
    have lt : H.f (st (lev t)) < 2 * H.f t := by
      by_contra hn; push Not at hn
      have := Nat.mul_le_mul_left M hn
      have : 2*H.f t ≤ M*H.f t := Nat.mul_le_mul_right _ hM
      nlinarith
    have := missed (B := B) s2 t2 hj.le (fun h => sp ((mS t (by omega)).2 h)) lt (Q4 t) fun b hb => by rw [h4] at hb; exact (mem_filter.1 hb).2.2
    have := Nat.mul_le_mul_left M this
    nlinarith
  have c5 : M * ((Ico u j).biUnion Q4).card ≤ 2 * H.E u := by
    have a1 := Nat.mul_le_mul_left M (card_biUnion_le (s := Ico u j) (t := Q4))
    rw [mul_sum] at a1
    have a2 := (sum_le_sum c4).trans_eq (mul_sum _ _ _).symm
    have := H.sum_f hu hj.le
    refine a1.trans (a2.trans (Nat.mul_le_mul_left 2 ?_))
    omega
  have cov : H.I j ⊆ Q1 ∪ Q2 ∪ Q3 ∪ (Ico u j).biUnion Q4 := by
    intro b hb
    rw [mem_union, mem_union, mem_union]
    obtain ⟨v, o, d1, d, d2, e, W, hq | ⟨r, hr, r1, r2, nc⟩⟩ := descend (B := B) hj.le hb
    · left; left; left; rw [h1]; exact mem_filter.2 ⟨hb, v, o, d1, d, d2, e, W, hq⟩
    have lt := W.lt
    have g1 := W.c1.1
    have hor := (B.ref v r hr).2.2.2 o W.ho
    by_cases cj : d-r.1 ∈ Com H B j r.2
    · left; left; right; rw [h2]
      refine mem_filter.2 ⟨hb, v, r, hr, j, (mT j).2 ⟨Or.inr rfl, le_rfl⟩, o, d1, d, d2, e, W, r1, r2, cj, ?_⟩
      by_contra hh; push Not at hh; exact nc ⟨hh.1, cj, hh.2⟩
    -- the step in which commonness is lost
    have ex : ∃ t, d-r.1 ∉ Com H B t r.2 := ⟨j, cj⟩
    obtain ⟨t', ht'⟩ : ∃ t', t' = Nat.find ex := ⟨_, rfl⟩
    have t1 : d-r.1 ∉ Com H B t' r.2 := ht' ▸ Nat.find_spec ex
    have t2 : t' ≤ j := ht' ▸ Nat.find_min' ex cj
    have t3 : ∀ s < t', d-r.1 ∈ Com H B s r.2 := fun s hs => by by_contra hh; have := Nat.find_min' ex hh; omega
    have t0 : t' ≠ 0 := by rintro h; rw [h] at t1; exact t1 (com_zero H B (by omega) (by omega))
    obtain ⟨t, rfl⟩ : ∃ t, t' = t+1 := ⟨t'-1, by omega⟩
    have ct := t3 t (by omega)
    have main : ∀ s ∈ T, s ≤ t → (d1-r.1 ∈ Com H B s r.2 ∧ d2-r.1 ∈ Com H B s r.2) ∨ b ∈ Q2 := by
      intro s hs hst
      by_cases hh : d1-r.1 ∈ Com H B s r.2 ∧ d2-r.1 ∈ Com H B s r.2
      · exact Or.inl hh
      · right; rw [h2]; refine mem_filter.2 ⟨hb, v, r, hr, s, hs, o, d1, d, d2, e, W, r1, r2, t3 s (by omega), ?_⟩
        tauto
    by_cases sp : t ∈ S
    · rcases main t ((mT t).2 ⟨Or.inl (Or.inl (Or.inr sp)), by omega⟩) le_rfl with ⟨a1, a2⟩ | h
      · left; right; rw [h3]
        exact mem_filter.2 ⟨hb, ⟨t, v, r⟩, mem_product.2 ⟨sp, mem_sigma.2 ⟨mem_univ _, hr⟩⟩, by show t < j; omega, o, d1, d, d2, e, W, a1, ct, a2, ct, t1⟩
      · left; left; right; exact h
    by_cases tu : t < u
    · rcases main t ((mT t).2 ⟨Or.inl (Or.inl (Or.inl tu)), by omega⟩) le_rfl with ⟨a1, a2⟩ | h
      · exfalso
        refine sp ((mS t (by omega)).2 (lost_special (H := H) (by omega) hor a1 ct a2 (by omega) (by omega) ?_ t1))
        rw [show o+r.1+(d-r.1) = o+d by ring]; exact H.anti (by omega) hj.le (mem_coe.1 W.a1.2.1)
      · left; left; right; exact h
    · obtain ⟨s1, s2, s3⟩ := hst (lev t) t (by omega) (by omega) rfl
      rcases main (st (lev t)) ((mT _).2 ⟨Or.inl (Or.inr ⟨lev t, lv1 t (by omega), rfl⟩), by omega⟩) s2 with ⟨a1, a2⟩ | h
      · right; rw [mem_biUnion]
        refine ⟨t, mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
        rw [h4]
        have : ∃ o' ∈ B.Occ r.2, o' + (d-r.1) ∉ H.C (t+1) := by
          by_contra hc; push Not at hc; exact t1 ⟨ct.1, ct.2.1, hc⟩
        obtain ⟨o', ho', hn⟩ := this
        refine mem_filter.2 ⟨hb, sp, r.2, o+r.1, d1-r.1, d-r.1, d2-r.1, by rw [e]; ring, hor, a1, t3 _ (by omega), a2, ?_, ?_, o', ho', mem_sdiff.2 ⟨ct.2.2 o' ho', hn⟩⟩
        · rw [e, show o+r.1+(d1-r.1) = o+d1 by ring]; exact W.a1
        · rw [e, show o+r.1+(d2-r.1) = o+d2 by ring]; exact W.a2
      · left; left; right; exact h
  have tot : H.E j ≤ Q1.card + Q2.card + Q3.card + ((Ico u j).biUnion Q4).card := by
    rw [← H.card_I hj.le]
    exact (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have c2' : Q2.card ≤ (G*((u + G*(D+1)*1536 + (2*M*(D+1)+2) + 1)*2)) * (2*H.f j) := c2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cT)))
  calc M * H.E j ≤ M * (Q1.card + Q2.card + Q3.card) + M * ((Ico u j).biUnion Q4).card := by rw [← mul_add]; exact Nat.mul_le_mul_left _ tot
    _ ≤ M * ((G*2) * (2*H.f j) + (G*((u + G*(D+1)*1536 + (2*M*(D+1)+2) + 1)*2)) * (2*H.f j) + (G*(D+1)*1536*G) * ((D+3) * (2*H.f j))) + 2 * H.E u := by gcongr
    _ = _ := by ring
end RP
