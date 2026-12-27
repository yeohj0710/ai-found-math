import RePairBound.Uniform

/-! Lemma 4: the number of pair types left by a special step, by joins and by the ends of the common part. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
/-- a window in `v` whose copy in the child `r` is common at time `s` and loses its middle cut in step `t` -/
def Los (H : Run w n R) (B : Hier w n G) (j s t : ℕ) (v : B.V) (r : ℤ × B.V) (o d1 d d2 : ℤ) : Prop := Win H B j v o d1 d d2 ∧
  d1-r.1 ∈ Com H B s r.2 ∧ d-r.1 ∈ Com H B s r.2 ∧ d2-r.1 ∈ Com H B s r.2 ∧ d-r.1 ∈ Com H B t r.2 ∧ d-r.1 ∉ Com H B (t+1) r.2
lemma wd_len {w : ℤ → α} {a b : ℤ} : (wd w a b).length = (b-a).toNat := by unfold wd; rw [List.length_ofFn]
/-- **Lemma 4, special step.** -/
theorem special_types {j t : ℕ} (htj : t < j) (hj : j < R) (v : B.V) (r : ℤ × B.V) (hr : r ∈ B.refs v) (Q : Finset ℤ)
    (hQ : ∀ b ∈ Q, ∃ o d1 d d2, b = o + d ∧ Los H B j t t v r o d1 d d2) : Q.card ≤ (Nat.log 2 n.toNat + 3) * (2 * H.f j) := by
  by_cases ne : Q.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
  obtain ⟨b0, hb0⟩ := ne
  obtain ⟨o, _, _, _, _, W0⟩ := hQ b0 hb0
  have ho := W0.1.ho
  have hor := (B.ref v r hr).2.2.2 o ho
  obtain ⟨F, hF⟩ : ∃ F : Finset ℤ, F = ((H.C j).image fun c => c - o).filter fun d => ∃ d1 d2, Los H B j t t v r o d1 d d2 := ⟨_, rfl⟩
  have mF : ∀ d, d ∈ F ↔ ∃ d1 d2, Los H B j t t v r o d1 d d2 := by
    intro d; rw [hF, mem_filter, mem_image]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨d1, d2, h⟩ := h; exact ⟨o+d, mem_coe.1 h.1.a1.2.1, by ring⟩
  have QF : ∀ b ∈ Q, ∃ d ∈ F, ∃ o' d1 d2, b = o' + d ∧ Win H B j v o' d1 d d2 ∧ Win H B j v o d1 d d2 := by
    intro b hb
    obtain ⟨o', d1, d, d2, e, L⟩ := hQ b hb
    have := L.1.tr hj.le ho
    exact ⟨d, (mF d).2 ⟨d1, d2, this, L.2⟩, o', d1, d2, e, L.1, this⟩
  have Fne : F.Nonempty := by obtain ⟨d, h, _⟩ := QF b0 hb0; exact ⟨d, h⟩
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = F.min' Fne := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = F.max' Fne := ⟨_, rfl⟩
  have loF : lo ∈ F := hlo ▸ min'_mem _ _
  have hiF : hi ∈ F := hhi ▸ max'_mem _ _
  have Flo : ∀ d ∈ F, lo ≤ d := fun d hd => hlo ▸ min'_le _ _ hd
  have Fhi : ∀ d ∈ F, d ≤ hi := fun d hd => hhi ▸ le_max' _ _ hd
  have lohi := Flo _ hiF
  have ss := H.anti (show t+1 ≤ j by omega) hj.le
  have sst := H.anti (show t ≤ j by omega) hj.le
  -- the tokens next to a lost cut
  have tok : ∀ d ∈ F, ∃ p, 0 < p ∧ Adj (H.C t) (o+d-p) (o+d) ∧ H.x t = wd w (o+d-p) (o+d) := by
    intro d hd
    obtain ⟨d1, d2, W, l1, l0, l2, _, l3⟩ := (mF d).1 hd
    have lt := W.lt
    obtain ⟨p, p0, _, a2, _, x1, _⟩ := lost_single (H := H) (by omega) (o := o+r.1) hor l1 l0 l2 (by omega) (by omega) (by rw [show o+r.1+(d-r.1) = o+d by ring]; exact ss (mem_coe.1 W.a1.2.1)) l3
    rw [show o+r.1+(d-r.1) = o+d by ring] at a2 x1
    exact ⟨p, p0, a2, x1⟩
  obtain ⟨p, p0, pa, px⟩ := tok hi hiF
  have xl : (H.x t).length = p.toNat := by rw [px, wd_len]; congr 1; ring
  have tok' : ∀ z c, Adj (H.C t) z c → wd w z c = H.x t → z = c - p := by
    intro z c h1 h2
    have := h1.2.2.1; have h3 := congrArg List.length h2; rw [wd_len, xl] at h3; omega
  obtain ⟨g1, g2, Wh, l1, l0, l2, _, l3⟩ := (mF hi).1 hiF
  obtain ⟨h1, h2, Wl, m1, m0, m2, _, _⟩ := (mF lo).1 loF
  have ltg := Wh.lt
  have chain : ∀ k : ℕ, o+lo ≤ o+hi-k*p → Adj (H.C t) (o+hi-k*p-p) (o+hi-k*p) ∧ wd w (o+hi-k*p-p) (o+hi-k*p) = H.x t := by
    intro k
    induction k with
    | zero => intro _; push_cast; rw [zero_mul, sub_zero]; exact ⟨pa, px.symm⟩
    | succ k ih =>
      push_cast
      rw [show o+hi-((k:ℤ)+1)*p = o+hi-k*p-p by ring]
      intro hk
      obtain ⟨a1, _⟩ := ih (by omega)
      obtain ⟨c, hc⟩ : ∃ c, c = o+hi-k*p-p := ⟨_, rfl⟩
      rw [← hc] at a1 hk ⊢
      have kp : 0 ≤ (k:ℤ)*p := by positivity
      rcases hk.eq_or_lt with e | e
      · obtain ⟨p', _, b1, b2⟩ := tok lo loF
        rw [e] at b1 b2
        have := tok' _ _ b1 b2.symm
        rw [this] at b1 b2; exact ⟨b1, b2.symm⟩
      · have cC : c ∈ H.C t := mem_coe.1 a1.1
        have s0 := H.sub (by omega : t ≤ R) (sst (mem_coe.1 Wl.a1.2.1))
        obtain ⟨z, hz⟩ := H.pred (by omega : t ≤ R) cC (by omega)
        by_cases hx : wd w z c = H.x t
        · have := tok' _ _ hz hx; rw [this] at hz hx; exact ⟨hz, hx⟩
        · exfalso
          have ns : ¬ Site w (H.C t) (H.x t) (H.y t) c := by rintro ⟨a, a', b1, _, b2, _⟩; rw [b1.left hz] at b2; exact hx b2
          have cS : c ∈ (H.C (t+1) : Set ℤ) := by by_contra hn; exact ns (((H.st t (by omega)).2 c (mem_coe.2 cC)).1 hn).1
          -- a copy that loses the last cut
          have : ∃ o' ∈ B.Occ r.2, o' + (hi-r.1) ∉ H.C (t+1) := by
            by_contra hc; push Not at hc; exact l3 ⟨l0.1, l0.2.1, hc⟩
          obtain ⟨o', ho', hn⟩ := this
          have ag : Ag (H.C t) (H.C t) (o+lo) (o'+(lo-r.1)) (g2-lo) := by
            intro d d1 d2
            have := com_ag H B (by omega : t ≤ R) m0 l2 hor ho' le_rfl (d := lo-r.1+d) (by omega) (by omega)
            rwa [show o+r.1+(lo-r.1+d) = o+lo+d by ring, show o'+(lo-r.1+d) = o'+(lo-r.1)+d by ring] at this
          have raw : Same w (o+lo) (o'+(lo-r.1)) (g2-lo) := by
            have := (B.raw _ _ hor o' ho').sub (p := lo-r.1) (m := g2-lo) m0.1 (by have := l2.2.1; omega)
            rwa [show o+r.1+(lo-r.1) = o+lo by ring] at this
          have e0 : o+lo+(c-(o+lo)) = c := by ring
          have lC : o+lo ∈ H.C t := sst (mem_coe.1 Wl.a1.2.1)
          have gC : o+g2 ∈ H.C t := sst (mem_coe.1 Wh.a2.2.1)
          have cC' : o'+(lo-r.1)+(c-(o+lo)) ∈ H.C t := (ag _ (by omega) (by omega)).1 (by rw [e0]; exact cC)
          have cS' : o'+(lo-r.1)+(c-(o+lo)) ∈ (H.C (t+1) : Set ℤ) := by
            by_contra hn'
            have s := (((H.st t (by omega)).2 _ (mem_coe.2 cC')).1 hn').1
            have := site_tr raw.symm ag.symm (d0 := 0) (d := c-(o+lo)) (e := g2-lo) le_rfl (by omega) (by omega) le_rfl
              ((ag 0 le_rfl (by omega)).1 (by rw [add_zero]; exact lC)) ((ag _ (by omega) le_rfl).1 (by rw [show o+lo+(g2-lo) = o+g2 by ring]; exact gC)) s
            rw [e0] at this; exact ns this
          have := step_agree (H.st t (by omega)) (H.st t (by omega)) raw ag (e0 := c-(o+lo)) (by omega) (by omega) (by rw [e0]; exact cC) (by rw [e0]; exact iff_of_true cS cS') (hi-lo) (by omega)
            (Or.inr ⟨g2-lo, by omega, le_rfl, by rw [show o+lo+(g2-lo) = o+g2 by ring]; exact gC⟩)
          rw [show o+lo+(hi-lo) = o+hi by ring, show o'+(lo-r.1)+(hi-lo) = o'+(hi-r.1) by ring] at this
          exact hn (mem_coe.1 (this.1 (ss (mem_coe.1 Wh.a1.2.1))))
  -- the block is uniform
  obtain ⟨l, hl⟩ : ∃ l : ℕ, hi - lo = l*p := by
    have d1 := Int.ediv_mul_le (hi-lo) p0.ne'
    have d2 := Int.lt_ediv_add_one_mul_self (hi-lo) p0
    have d3 := Int.ediv_nonneg (show 0 ≤ hi-lo by omega) p0.le
    refine ⟨((hi-lo)/p).toNat, ?_⟩
    rw [Int.toNat_of_nonneg d3]
    have := (chain ((hi-lo)/p).toNat (by rw [Int.toNat_of_nonneg d3]; omega)).1.2.2.2 _ (mem_coe.2 (sst (mem_coe.1 Wl.a1.2.1)))
    rw [Int.toNat_of_nonneg d3] at this
    have e : ((hi-lo)/p+1)*p = (hi-lo)/p*p+p := by ring
    omega
  have kl : ∀ k : ℕ, k ≤ l → (k:ℤ)*p ≤ l*p := fun k hk => mul_le_mul_of_nonneg_right (by exact_mod_cast hk) p0.le
  have hin := H.sub hj.le (mem_coe.1 Wh.a1.2.1); have lon := H.sub hj.le (mem_coe.1 Wl.a1.2.1)
  have iv : ∃ q l i, Inv H t (o+lo) (hi-lo) q l i := by
    by_cases l00 : l = 0
    · have : hi = lo := by rw [l00] at hl; push_cast at hl; omega
      refine ⟨1, 0, 0, ⟨one_pos, by simp, by simpa using H.n1, by push_cast; omega, fun x x1 x2 => ?_, fun x x1 x2 => by exfalso; push_cast at x2; omega, ?_⟩⟩
      · push_cast at x2
        obtain rfl : x = o+lo := by omega
        exact iff_of_true (mem_coe.2 (sst (mem_coe.1 Wl.a1.2.1))) (one_dvd _)
      · rw [card_eq_zero.2]; rw [filter_eq_empty_iff]; intro x _; push_cast; omega
    refine ⟨p, l, 0, ⟨p0, by rw [pow_zero]; omega, by simpa using H.n1, hl.ge, fun x x1 x2 => ?_, fun x x1 x2 => ?_, ?_⟩⟩
    · constructor
      · intro hx
        have d1 := Int.ediv_mul_le (o+hi-x) p0.ne'
        have d2 := Int.lt_ediv_add_one_mul_self (o+hi-x) p0
        have d3 := Int.ediv_nonneg (show 0 ≤ o+hi-x by omega) p0.le
        have := (chain ((o+hi-x)/p).toNat (by rw [Int.toNat_of_nonneg d3]; omega)).1.2.2.2 _ hx
        rw [Int.toNat_of_nonneg d3] at this
        have e : ((o+hi-x)/p+1)*p = (o+hi-x)/p*p+p := by ring
        exact ⟨l - (o+hi-x)/p, by rw [mul_sub]; have := mul_comm p (l:ℤ); have := mul_comm p ((o+hi-x)/p); omega⟩
      · rintro ⟨z, hz⟩
        have z0 : 0 ≤ z := by by_contra hh; have : p*z < 0 := mul_neg_of_pos_of_neg p0 (by omega); omega
        have z1 : z ≤ l := by by_contra hh; have : p*(l+1) ≤ p*z := mul_le_mul_of_nonneg_left (by omega) p0.le; have : p*((l:ℤ)+1) = l*p+p := by ring
                              omega
        have e : ((l - z).toNat : ℤ) = l - z := Int.toNat_of_nonneg (by omega)
        have := (chain (l-z).toNat (by rw [e, sub_mul]; have := mul_comm p z; omega)).1.2.1
        rw [e, sub_mul] at this
        convert this using 1; have := mul_comm p z; omega
    · -- letters
      have wk : ∀ k : ℕ, k ≤ l → ∀ i, 0 ≤ i → i < p → w (o+hi-k*p-p+i) = w (o+hi-p+i) := by
        intro k hk i i1 i2
        have := (chain k (by have := kl k hk; omega)).2.trans px
        exact ((wd_eq (by omega) (by omega)).1 this).2 i i1 (by omega)
      have d1 := Int.emod_add_mul_ediv x p
      have r1 := Int.emod_nonneg x p0.ne'; have r2 := Int.emod_lt_of_pos x p0
      have d3 := Int.ediv_nonneg x1 p0.le
      have z1 : x/p+2 ≤ l := by
        by_contra hh; have : p*(l-1) ≤ p*(x/p) := mul_le_mul_of_nonneg_left (by omega) p0.le
        have e : p*((l:ℤ)-1) = l*p-p := by ring
        omega
      have e1 : ((l - x/p - 1).toNat : ℤ) = l - x/p - 1 := Int.toNat_of_nonneg (by omega)
      have e2 : ((l - x/p - 2).toNat : ℤ) = l - x/p - 2 := Int.toNat_of_nonneg (by omega)
      have u1 := wk (l-x/p-1).toNat (by omega) (x%p) r1 r2
      have u2 := wk (l-x/p-2).toNat (by omega) (x%p) r1 r2
      rw [e1] at u1; rw [e2] at u2
      rw [show o+lo+x = o+hi-(l-x/p-1)*p-p+x%p by linarith [mul_comm p (x/p)], show o+hi-(l-x/p-1)*p-p+x%p+p = o+hi-(l-x/p-2)*p-p+x%p by ring, u1, u2]
    · rw [card_eq_zero.2]; rw [filter_eq_empty_iff]; intro x _; omega
  obtain ⟨q0, l0', i0, iv⟩ := iv
  obtain ⟨q, l', i, I⟩ := inv_run htj.le hj.le iv (mem_coe.1 Wl.a1.2.1) (by rw [show o+lo+(hi-lo) = o+hi by ring]; exact mem_coe.1 Wh.a1.2.1)
  have il : i ≤ Nat.log 2 n.toNat := by
    have hn := H.n1
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    have := I.i2; zify; rw [Int.toNat_of_nonneg (by omega)]; exact this
  have q0' := I.q0
  -- offsets outside of the uniform prefix
  obtain ⟨K, hK⟩ : ∃ K : Finset ℤ, K = insert lo (insert (lo+l'*q) (((H.C j).filter fun x => o+lo+l'*q < x ∧ x ≤ o+lo+(hi-lo)).image fun c => c - o)) := ⟨_, rfl⟩
  have cK : K.card ≤ i + 2 := by
    rw [hK]; refine (card_insert_le _ _).trans ?_
    have := card_insert_le (lo+l'*q) (((H.C j).filter fun x => o+lo+l'*q < x ∧ x ≤ o+lo+(hi-lo)).image fun c => c - o)
    have := (card_image_le (s := (H.C j).filter fun x => o+lo+l'*q < x ∧ x ≤ o+lo+(hi-lo)) (f := fun c => c - o)).trans I.tail
    omega
  have sp := card_filter_add_card_filter_not (s := Q) (fun b => ∃ o' d1 d d2, d ∈ K ∧ b = o' + d ∧ Win H B j v o' d1 d d2)
  have s1 : (Q.filter fun b => ∃ o' d1 d d2, d ∈ K ∧ b = o' + d ∧ Win H B j v o' d1 d d2).card ≤ K.card * (2 * H.f j) := by
    have : ∀ b ∈ Q.filter (fun b => ∃ o' d1 d d2, d ∈ K ∧ b = o' + d ∧ Win H B j v o' d1 d d2), ∃ d, d ∈ K ∧ ∃ o' d1 d2, b = o' + d ∧ Win H B j v o' d1 d d2 := by
      intro b hb; obtain ⟨o', d1, d, d2, h1, h2⟩ := (mem_filter.1 hb).2; exact ⟨d, h1, o', d1, d2, h2⟩
    choose! k hk hk2 using this
    refine card_fib _ K k _ hk fun x _ Q' hQ' hx => off_bound hj v x Q' fun b hb => ?_
    have := hk2 b (hQ' hb); rwa [hx b hb] at this
  have s2 : (Q.filter fun b => ¬ ∃ o' d1 d d2, d ∈ K ∧ b = o' + d ∧ Win H B j v o' d1 d d2).card ≤ 2 * H.f j := by
    refine H.sites hj (u := wd w (o+lo) (o+lo+q)) (v := wd w (o+lo) (o+lo+q)) _ fun b hb => ?_
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    obtain ⟨d, dF, o', d1, d2, rfl, W', W⟩ := QF b hb1
    have dK : d ∉ K := fun h => hb2 ⟨o', d1, d, d2, h, rfl, W'⟩
    have g1 := Flo d dF; have g2 := Fhi d dF
    rw [hK, mem_insert, mem_insert, mem_image] at dK; push Not at dK
    obtain ⟨n1, n2, n3⟩ := dK
    have dl : d < lo+l'*q := by
      by_contra hh
      exact n3 (o+d) (mem_filter.2 ⟨mem_coe.1 W.a1.2.1, by omega, by omega⟩) (by ring)
    obtain ⟨z, hz⟩ := (I.uni (o+d) (by omega) (by omega)).1 W.a1.2.1
    have z0 : 0 < z := by by_contra hh; have : q*z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos q0'.le (by omega); omega
    have z1 : z < l' := by by_contra hh; have : q*l' ≤ q*z := mul_le_mul_of_nonneg_left (by omega) q0'.le; have := mul_comm q (l':ℤ); omega
    have a1 := I.uni.adj q0' (k := (z-1).toNat) (by omega); have a2 := I.uni.adj q0' (k := z.toNat) (by omega)
    have w1 := I.word (k := (z-1).toNat) (by omega); have w2 := I.word (k := z.toNat) (by omega)
    rw [show ((z-1).toNat:ℤ) = z-1 by omega, show z-1+1 = z by ring] at a1 w1
    rw [show (z.toNat:ℤ) = z by omega] at a2 w2
    have e : o+lo+z*q = o+d := by linarith [mul_comm q z]
    rw [e] at a1 a2 w1 w2
    have b1 := W.a1.left a1; have b2 := W.a2.right a2
    rw [← b1] at w1; rw [← b2] at w2
    have lt := W.lt
    have raw := B.raw v o' W'.ho o W.ho
    have c1 := W.c1.1; have c2 := W.c2.2.1
    refine ⟨_, _, W'.a1, W'.a2, ?_, ?_⟩
    · rw [← w1, wd_eq (by omega) (by omega)]; exact ⟨by ring, raw.sub (p := d1) (m := o'+d-(o'+d1)) c1 (by omega)⟩
    · rw [← w2, wd_eq (by omega) (by omega)]; exact ⟨by ring, raw.sub (p := d) (m := o'+d2-(o'+d)) (by omega) (by omega)⟩
  have := Nat.mul_le_mul_right (2 * H.f j) (cK.trans (show i+2 ≤ Nat.log 2 n.toNat + 2 by omega))
  have e : (Nat.log 2 n.toNat + 3) * (2 * H.f j) = (Nat.log 2 n.toNat + 2) * (2 * H.f j) + 2 * H.f j := by ring
  omega
/-- windows that cross a join -/
lemma join_bound {j : ℕ} (hj : j < R) (Q : Finset ℤ) (hQ : ∀ b ∈ Q, ∃ v o d1 d d2, b = o + d ∧ Win H B j v o d1 d d2 ∧ ∃ q ∈ B.joins v, d1 < q ∧ q < d2) : Q.card ≤ (G*2) * (2*H.f j) := by
  have : ∀ b ∈ Q, ∃ k : (Σ v : B.V, ℤ) × Bool, k ∈ (univ.sigma B.joins) ×ˢ (univ : Finset Bool) ∧ ∃ o d1 d d2, b = o + d ∧ Win H B j k.1.1 o d1 d d2 ∧ d1 < k.1.2 ∧ k.1.2 < d2 ∧ (k.2 = true ↔ k.1.2 ≤ d) := by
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
      refine off_bound hj x.1.1 e Q' fun b hb => ?_
      obtain ⟨o, d1, d, d2, rfl, W, r1, r2, r3⟩ := hk2 b (hQ' hb)
      rw [hx _ hb] at W r1 r2 r3
      have : d = e := by
        rcases lt_trichotomy d e with h | h | h
        · have := W.order hj.le W0 h; have : (x.1.2 ≤ d ↔ x.1.2 ≤ e) := r3.symm.trans q3; omega
        · exact h
        · have := W0.order hj.le W h; have : (x.1.2 ≤ d ↔ x.1.2 ≤ e) := r3.symm.trans q3; omega
      subst this; exact ⟨o, d1, d2, rfl, W⟩
    · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
  · rw [card_product, card_sigma, card_univ, Fintype.card_bool]; exact Nat.mul_le_mul_right _ B.totj
/-- windows at the end of the common part of a child -/
lemma end_bound {j : ℕ} (hj : j < R) (T : Finset ℕ) (hT : ∀ s ∈ T, s ≤ j) (Q : Finset ℤ)
    (hQ : ∀ b ∈ Q, ∃ v, ∃ r ∈ B.refs v, ∃ s ∈ T, ∃ o d1 d d2, b = o + d ∧ Win H B j v o d1 d d2 ∧ r.1 ≤ d1 ∧ d2 ≤ r.1 + B.len r.2 ∧ d-r.1 ∈ Com H B s r.2 ∧ (d1-r.1 ∉ Com H B s r.2 ∨ d2-r.1 ∉ Com H B s r.2)) :
    Q.card ≤ (G*(T.card*2)) * (2*H.f j) := by
  have : ∀ b ∈ Q, ∃ k : (Σ v : B.V, ℤ × B.V) × ℕ × Bool, k ∈ (univ.sigma B.refs) ×ˢ T ×ˢ (univ : Finset Bool) ∧ ∃ o d1 d d2, b = o + d ∧ Win H B j k.1.1 o d1 d d2 ∧
      k.1.2 ∈ B.refs k.1.1 ∧ k.2.1 ≤ j ∧ d-k.1.2.1 ∈ Com H B k.2.1 k.1.2.2 ∧ (if k.2.2 then d1-k.1.2.1 ∉ Com H B k.2.1 k.1.2.2 else d2-k.1.2.1 ∉ Com H B k.2.1 k.1.2.2) := by
    intro b hb
    obtain ⟨v, r, hr, s, hs, o, d1, d, d2, e, W, _, _, c0, c⟩ := hQ b hb
    rcases c with c | c
    · exact ⟨⟨⟨v, r⟩, s, true⟩, mem_product.2 ⟨mem_sigma.2 ⟨mem_univ _, hr⟩, mem_product.2 ⟨hs, mem_univ _⟩⟩, o, d1, d, d2, e, W, hr, hT s hs, c0, by simpa using c⟩
    · exact ⟨⟨⟨v, r⟩, s, false⟩, mem_product.2 ⟨mem_sigma.2 ⟨mem_univ _, hr⟩, mem_product.2 ⟨hs, mem_univ _⟩⟩, o, d1, d, d2, e, W, hr, hT s hs, c0, by simpa using c⟩
  haveI ii : Nonempty ((Σ v : B.V, ℤ × B.V) × ℕ × Bool) := ⟨⟨⟨B.root, 0, B.root⟩, 0, true⟩⟩
  choose! k hk hk2 using this
  refine (card_fib Q _ k (2*H.f j) hk fun x _ Q' hQ' hx => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · by_cases ne : Q'.Nonempty
    · obtain ⟨b0, hb0⟩ := ne
      obtain ⟨o0, e1, e, e2, _, W0, r0, s0, c0, c1⟩ := hk2 b0 (hQ' hb0)
      rw [hx b0 hb0] at W0 r0 s0 c0 c1
      refine off_bound hj x.1.1 e Q' fun b hb => ?_
      obtain ⟨o, d1, d, d2, rfl, W, _, _, c0', c1'⟩ := hk2 b (hQ' hb)
      rw [hx _ hb] at W c0' c1'
      have hor := (B.ref _ _ r0).2.2.2 o W.ho
      have W0 := W0.tr hj.le W.ho
      have an := H.anti s0 hj.le
      have cv : ∀ {a b c : ℤ}, a - x.1.2.1 ∈ Com H B x.2.1 x.1.2.2 → b - x.1.2.1 ∈ Com H B x.2.1 x.1.2.2 → a ≤ c → c ≤ b → o + c ∈ H.C j → c - x.1.2.1 ∈ Com H B x.2.1 x.1.2.2 := by
        intro a b c h1 h2 h3 h4 h5
        exact com_conv H B (by omega) h1 h2 hor (by omega) (by omega) (by rw [show o+x.1.2.1+(c-x.1.2.1) = o+c by ring]; exact an h5)
      have l := W.lt; have l' := W0.lt
      have : d = e := by
        rcases lt_trichotomy d e with h | h | h
        · have g := W.order hj.le W0 h
          split_ifs at c1 c1' with hh
          · exact absurd (cv c0' c0 g.1 l'.1.le (mem_coe.1 W0.a1.1)) c1
          · exact absurd (cv c0' c0 l.2.le g.2 (mem_coe.1 W.a2.2.1)) c1'
        · exact h
        · have g := W0.order hj.le W h
          split_ifs at c1 c1' with hh
          · exact absurd (cv c0 c0' g.1 l.1.le (mem_coe.1 W.a1.1)) c1'
          · exact absurd (cv c0 c0' l'.2.le g.2 (mem_coe.1 W0.a2.2.1)) c1
      subst this; exact ⟨o, d1, d2, rfl, W⟩
    · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
  · rw [card_product, card_product, card_sigma, card_univ, Fintype.card_bool]; exact Nat.mul_le_mul_right _ B.totr
end RP
