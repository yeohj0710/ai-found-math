import RePairBound.Cubes

/-! Lemma 3: the number of special steps. The later history of a block of equal tokens. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
lemma Wt_eq {t : ℕ} {a p : ℤ} (hc : Cube H t a p) {k i : ℤ} (h1 : k ≤ i) (h2 : i < k+3*p) : Wt w a p k i = w (a-k+i) := by
  unfold Wt; rw [← cube_raw hc (i-k) (by omega) (by omega)]; congr 1; ring
lemma same_rec {t t' : ℕ} (h : t ≤ t') (ht : t' ≤ R) {a p a' p' : ℤ} (hc : Cube H t a p) (hc' : Cube H t' a' p') {v : B.V} {o o' j : ℤ} (ho : o ∈ B.Occ v) (ho' : o' ∈ B.Occ v)
    (h1 : o ≤ a) (h2 : a+3*p ≤ o + B.len v) (h1' : o' ≤ a') (h2' : a'+3*p' ≤ o' + B.len v) {P : ℤ} (P1 : P ≤ p) (P2 : P ≤ p') (P0 : 0 < P) (d1 : 8*p < 8*p'+P) (d2 : 8*p' < 8*p+P)
    (d3 : 8*(o+j-a) < 8*(o'+j-a')+P) (d4 : 8*(o'+j-a') < 8*(o+j-a)+P) : p = p' ∧ Same w a a' p := by
  have p0 := hc.1; have q0 := hc'.1
  refine cube_uniq h ht (k := a-o) (k' := a'-o') hc hc' ?_ (by omega)
  refine row_eq (c := fun i => w (o+i)) (k := a-o) (k' := a'-o') (lo := max (a-o) (a'-o')) p0 q0 (fun i => ?_) (fun i => ?_) (fun i i1 i2 => ?_) (fun i i1 i2 => ?_) (le_max_left _ _) (le_max_right _ _) (by omega) (by omega)
  · unfold Wt; rw [show i+p-(a-o) = i-(a-o)+p by ring, Int.add_emod_right]
  · unfold Wt; rw [show i+p'-(a'-o') = i-(a'-o')+p' by ring, Int.add_emod_right]
  · rw [Wt_eq hc i1 i2]; congr 1; ring
  · rw [Wt_eq hc' i1 i2, show a'-(a'-o')+i = o'+i by ring]; exact B.raw v o' ho' o ho i (by omega) (by omega)
/-- **Lemma 3.** -/
theorem special_count (H : Run w n R) (B : Hier w n G) : ((range R).filter (Special H)).card ≤ G * (Nat.log 2 n.toNat + 1) * 1536 := by
  have ex : ∀ r ∈ (range R).filter (Special H), ∃ k : (Σ v : B.V, ℤ) × ℕ × ℕ × ℕ × Bool, k ∈ (univ.sigma B.joins) ×ˢ (range (Nat.log 2 n.toNat + 1)) ×ˢ (range 16) ×ˢ (range 48) ×ˢ (univ : Finset Bool) ∧
      ∃ t ≤ R, ∃ a p, Cube H t a p ∧ (∃ b ∈ H.C r \ H.C (r+1), ∃ a' c', Adj (H.C r) a' b ∧ Adj (H.C r) b c' ∧ c' - a' = (if k.2.2.2.2 then 2 else 3)*p ∧ ∀ i, 0 ≤ i → i < c' - a' → w (a'+i) = w (a + i % p)) ∧
        ∃ o ∈ B.Occ k.1.1, o ≤ a ∧ a+3*p ≤ o + B.len k.1.1 ∧ a < o + k.1.2 ∧ k.2.1 = Nat.log 2 p.toNat ∧ k.2.2.1 = 8*p.toNat/2^k.2.1 ∧ k.2.2.2.1 = 8*(o+k.1.2-a).toNat/2^k.2.1 := by
    intro r hr
    obtain ⟨t, ht, a, p, hc, b, hb, a', c', k1, k2, k3, k4⟩ := (mem_filter.1 hr).2
    have p0 := hc.1
    have s1 := H.sub ht (mem_coe.1 hc.2.1.1); have s2 := H.sub ht (mem_coe.1 hc.2.2.2.1.2.1)
    obtain ⟨v, o, ho, q, hq, q1, q2, q3, q4⟩ := B.factor s1.1 s2.2 (by omega)
    have l1 := Nat.pow_log_le_self 2 (show p.toNat ≠ 0 by omega)
    have l2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p.toNat
    rw [pow_succ] at l2
    have pw : 0 < 2^Nat.log 2 p.toNat := by positivity
    refine ⟨⟨⟨v, q⟩, Nat.log 2 p.toNat, 8*p.toNat/2^Nat.log 2 p.toNat, 8*(o+q-a).toNat/2^Nat.log 2 p.toNat, decide (c'-a' = 2*p)⟩, ?_, t, ht, a, p, hc, ⟨b, hb, a', c', k1, k2, ?_, k4⟩, o, ho, q1, q2, q3, rfl, rfl, rfl⟩
    · simp only [mem_product, mem_sigma, mem_univ, mem_range, true_and, and_true]
      refine ⟨hq, Nat.lt_succ_of_le (Nat.log_mono_right (by omega)), (Nat.div_lt_iff_lt_mul pw).2 (by omega), (Nat.div_lt_iff_lt_mul pw).2 (by omega)⟩
    · by_cases h : c'-a' = 2*p
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, if_false]; rcases k3 with k3 | k3
        · exact absurd k3 h
        · exact k3
  haveI : Nonempty ((Σ v : B.V, ℤ) × ℕ × ℕ × ℕ × Bool) := ⟨⟨⟨B.root, 0⟩, 0, 0, 0, true⟩⟩
  choose! k hk hk2 using ex
  have := card_le_card_of_injOn k hk ?_
  · refine this.trans ?_
    rw [card_product, card_product, card_product, card_product, card_sigma, card_range, card_range, card_range, card_univ, Fintype.card_bool]
    have := Nat.mul_le_mul_right ((Nat.log 2 n.toNat + 1) * 1536) B.totj
    calc _ = (∑ v, (B.joins v).card) * ((Nat.log 2 n.toNat + 1) * 1536) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · intro r hr r' hr' he
    obtain ⟨t, ht, a, p, hc, ⟨b, hb, a1, c1, k1, k2, k3, k4⟩, o, ho, q1, q2, q3, e1, e2, e3⟩ := hk2 r hr
    obtain ⟨t', ht', a', p', hc', ⟨b', hb', a1', c1', k1', k2', k3', k4'⟩, o', ho', q1', q2', q3', e1', e2', e3'⟩ := hk2 r' hr'
    rw [← he] at k3' ho' q2' q3' e1' e2' e3'
    have p0 := hc.1; have p0' := hc'.1
    obtain ⟨P, hP⟩ : ∃ P, P = 2^(k r).2.1 := ⟨_, rfl⟩
    have P1 : P ≤ p.toNat := by rw [hP, e1]; exact Nat.pow_log_le_self 2 (by omega)
    have P1' : P ≤ p'.toNat := by rw [hP, e1']; exact Nat.pow_log_le_self 2 (by omega)
    have P0 : 0 < P := by rw [hP]; positivity
    rw [← hP] at e2 e3 e2' e3'
    have m1 := Nat.div_add_mod (8*p.toNat) P; have m2 := Nat.div_add_mod (8*p'.toNat) P
    have m3 := Nat.div_add_mod (8*(o+(k r).1.2-a).toNat) P; have m4 := Nat.div_add_mod (8*(o'+(k r).1.2-a').toNat) P
    have n1 := Nat.mod_lt (8*p.toNat) P0; have n2 := Nat.mod_lt (8*p'.toNat) P0
    have n3 := Nat.mod_lt (8*(o+(k r).1.2-a).toNat) P0; have n4 := Nat.mod_lt (8*(o'+(k r).1.2-a').toNat) P0
    rw [← e2] at m1; rw [← e2'] at m2; rw [← e3] at m3; rw [← e3'] at m4
    have sm : p = p' ∧ Same w a a' p := by
      rcases le_total t t' with h | h
      · exact same_rec h ht' hc hc' (j := (k r).1.2) ho ho' q1 q2 q1' q2' (P := P) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨h1, h2⟩ := same_rec h ht hc' hc (j := (k r).1.2) ho' ho q1' q2' q1 q2 (P := P) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact ⟨h1.symm, by rw [← h1]; exact h2.symm⟩
    obtain ⟨rfl, sm⟩ := sm
    have o1 := k1.2.2.1; have o2 := k2.2.2.1; have o1' := k1'.2.2.1; have o2' := k2'.2.2.1
    have wde : wd w a1 c1 = wd w a1' c1' := by
      rw [wd_eq (by omega) (by omega)]
      refine ⟨by rw [k3, k3'], fun i i1 i2 => ?_⟩
      rw [k4 i i1 i2, k4' i i1 (by rw [k3', ← k3]; exact i2)]
      exact sm _ (Int.emod_nonneg _ p0.ne') (Int.emod_lt_of_pos _ p0)
    have r1 := mem_range.1 (mem_filter.1 hr).1; have r2 := mem_range.1 (mem_filter.1 hr').1
    rcases lt_trichotomy r r' with h | h | h
    · exact absurd wde (H.fresh h r2 hb k1 k2 hb' k1' k2')
    · exact h
    · exact absurd wde.symm (H.fresh h r1 hb' k1' k2' hb k1 k2)
/-! ### A uniform block later -/
def Uni (S : Set ℤ) (β q : ℤ) (l : ℕ) : Prop := ∀ x, β ≤ x → x ≤ β+l*q → (x ∈ S ↔ q ∣ x-β)
lemma Uni.adj {S : Set ℤ} {β q : ℤ} {l : ℕ} (h : Uni S β q l) (hq : 0 < q) {k : ℕ} (hk : k < l) : Adj S (β+k*q) (β+(k+1)*q) := by
  have h1 : ((k:ℤ)+1)*q ≤ l*q := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hq.le
  have e : ((k:ℤ)+1)*q = k*q+q := by ring
  have h0 : 0 ≤ (k:ℤ)*q := by positivity
  refine ⟨(h _ (by omega) (by omega)).2 ⟨k, by ring⟩, (h _ (by omega) (by omega)).2 ⟨k+1, by ring⟩, by omega, fun c hc => ?_⟩
  by_contra hn; push Not at hn
  obtain ⟨z, hz⟩ := (h c (by omega) (by omega)).1 hc
  have z1 : (k:ℤ) < z := by by_contra hh; have : q*z ≤ q*k := mul_le_mul_of_nonneg_left (by omega) hq.le; have := mul_comm q (k:ℤ); omega
  have z2 : z < k+1 := by by_contra hh; have : q*(k+1) ≤ q*z := mul_le_mul_of_nonneg_left (by omega) hq.le; have := mul_comm q ((k:ℤ)+1); omega
  omega
structure Inv (H : Run w n R) (τ : ℕ) (β L q : ℤ) (l i : ℕ) : Prop where
  q0 : 0 < q
  i1 : (2:ℤ)^i ≤ q
  i2 : (2:ℤ)^i ≤ n
  len : l*q ≤ L
  uni : Uni (H.C τ) β q l
  per : ∀ x, 0 ≤ x → x+q < l*q → w (β+x) = w (β+x+q)
  tail : ((H.C τ).filter fun x => β+l*q < x ∧ x ≤ β+L).card ≤ i
lemma Inv.word {τ : ℕ} {β L q : ℤ} {l i : ℕ} (h : Inv H τ β L q l i) {k : ℕ} (hk : k < l) : wd w (β+k*q) (β+(k+1)*q) = wd w β (β+q) := by
  have q0 := h.q0
  rw [wd_eq (by nlinarith) (by omega)]
  refine ⟨by ring, fun x x1 x2 => ?_⟩
  have x3 : x < q := by have e : β+((k:ℤ)+1)*q-(β+k*q) = q := by ring
                        omega
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih (by omega) (by have e : β+((k:ℤ)+1)*q-(β+k*q) = q := by ring
                              omega)
    rw [← this]
    have h1 : ((k:ℤ)+1+1)*q ≤ l*q := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) q0.le
    have e : ((k:ℤ)+1+1)*q = k*q+q+q := by ring
    have h0 : 0 ≤ (k:ℤ)*q := by positivity
    have := h.per (k*q+x) (by omega) (by omega)
    push_cast
    rw [show β+((k:ℤ)+1)*q+x = β+(k*q+x)+q by ring, ← this]; congr 1; ring
lemma inv_step {τ : ℕ} (hτ : τ < R) {β L q : ℤ} {l i : ℕ} (h : Inv H τ β L q l i) (h1 : β ∈ H.C (τ+1)) (h2 : β+L ∈ H.C (τ+1)) : ∃ q l i, Inv H (τ+1) β L q l i := by
  have q0 := h.q0
  have st := H.st τ hτ
  have sb := H.anti (Nat.le_succ τ) (by omega : τ+1 ≤ R)
  have Ln : L ≤ n := by have := H.sub (by omega) h1; have := H.sub (by omega) h2; omega
  have mem : ∀ k : ℕ, k ≤ l → β+k*q ∈ H.C τ := by
    intro k hk
    have : (k:ℤ)*q ≤ l*q := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) q0.le
    have : 0 ≤ (k:ℤ)*q := by positivity
    exact mem_coe.1 ((h.uni _ (by omega) (by omega)).2 ⟨k, by ring⟩)
  have idx : ∀ x, β ≤ x → x ≤ β+l*q → x ∈ H.C τ → ∃ k : ℕ, k ≤ l ∧ x = β+k*q := by
    intro x x1 x2 hx
    obtain ⟨z, hz⟩ := (h.uni x x1 x2).1 (mem_coe.2 hx)
    have z0 : 0 ≤ z := by by_contra hh; have : q*z < 0 := mul_neg_of_pos_of_neg q0 (by omega); omega
    have z1 : z ≤ l := by by_contra hh; have : q*(l+1) ≤ q*z := mul_le_mul_of_nonneg_left (by omega) q0.le; have : q*((l:ℤ)+1) = l*q+q := by ring
                          omega
    exact ⟨z.toNat, by omega, by rw [Int.toNat_of_nonneg z0]; linarith⟩
  have site : ∀ k : ℕ, k+1 < l → (Site w (H.C τ) (H.x τ) (H.y τ) (β+(k+1:ℕ)*q) ↔ H.x τ = wd w β (β+q) ∧ H.y τ = wd w β (β+q)) := by
    intro k hk
    have a1 := h.uni.adj q0 (k := k) (by omega); have a2 := h.uni.adj q0 (k := k+1) hk
    have w1 := h.word (k := k) (by omega); have w2 := h.word (k := k+1) hk
    push_cast at a1 a2 w1 w2 ⊢
    constructor
    · rintro ⟨a, c, b1, b2, b3, b4⟩
      obtain rfl := b1.left a1; obtain rfl := b2.right a2
      exact ⟨b3.symm.trans w1, b4.symm.trans w2⟩
    · rintro ⟨b1, b2⟩; exact ⟨_, _, a1, a2, w1.trans b1.symm, w2.trans b2.symm⟩
  by_cases A : 2 ≤ l ∧ H.x τ = wd w β (β+q) ∧ H.y τ = wd w β (β+q)
  · obtain ⟨l2, A⟩ := A
    have par : ∀ k : ℕ, k < l → (β+k*q ∈ H.C (τ+1) ↔ k % 2 = 0) := by
      intro k; induction k with
      | zero => intro _; simpa using h1
      | succ k ih =>
        intro hk
        have := ih (by omega)
        have a1 := h.uni.adj q0 (k := k) (by omega)
        have s := st.2 _ (mem_coe.2 (mem (k+1) hk.le))
        have : β+(k+1:ℕ)*q ∉ H.C (τ+1) ↔ β+k*q ∈ H.C (τ+1) := by
          rw [← mem_coe, s]
          refine ⟨fun z => z.2 _ (by push_cast; exact a1), fun z => ⟨(site k hk).2 A, fun a ha => ?_⟩⟩
          rw [ha.left (by push_cast; exact a1)]; exact z
        have z : (k+1)%2 = 0 ↔ ¬ k%2 = 0 := by omega
        rw [z]; tauto
    have pare : l % 2 = 0 → β+l*q ∈ H.C (τ+1) := by
      intro hl
      by_contra hn
      have a1 := h.uni.adj q0 (k := l-1) (by omega)
      have e : ((l-1:ℕ):ℤ)+1 = l := by omega
      rw [e] at a1
      have s := ((st.2 _ (mem_coe.2 (mem l le_rfl))).1 hn).2 _ a1
      have := (par (l-1) (by omega)).1 s; omega
    have l2q : (2:ℤ)*q ≤ l*q := mul_le_mul_of_nonneg_right (by exact_mod_cast l2) q0.le
    have lc : ((l/2:ℕ):ℤ)*(2*q) = l*q - ((l%2:ℕ):ℤ)*q := by
      have : (l:ℤ) = 2*((l/2:ℕ):ℤ) + ((l%2:ℕ):ℤ) := by omega
      rw [show ((l/2:ℕ):ℤ)*(2*q) = (2*((l/2:ℕ):ℤ))*q by ring, ← sub_mul]; congr 1; omega
    have lm : 0 ≤ ((l%2:ℕ):ℤ)*q := by positivity
    have lm1 : ((l%2:ℕ):ℤ)*q ≤ 1*q := mul_le_mul_of_nonneg_right (by omega) q0.le
    refine ⟨2*q, l/2, i+1, ⟨by omega, by rw [pow_succ]; have := h.i1; omega, by rw [pow_succ]; have := h.i1; have := h.len; omega, by have := h.len; omega, fun x x1 x2 => ?_, fun x x1 x2 => ?_, ?_⟩⟩
    · constructor
      · intro hx
        obtain ⟨k, k1, rfl⟩ := idx x x1 (by omega) (sb hx)
        have : k % 2 = 0 := by
          rcases k1.lt_or_eq with h3 | rfl
          · exact (par k h3).1 (mem_coe.1 hx)
          · by_contra hh
            rw [show ((k%2:ℕ):ℤ) = 1 by omega] at lc; omega
        exact ⟨(k/2:ℕ), by have : (k:ℤ) = 2*((k/2:ℕ):ℤ) := by omega
                           rw [add_sub_cancel_left]; nth_rw 1 [this]; ring⟩
      · rintro ⟨z, hz⟩
        obtain ⟨k, k1, rfl⟩ := idx x x1 (by omega) (mem_coe.1 ((h.uni x x1 (by omega)).2 ⟨2*z, by rw [hz]; ring⟩))
        have kz : (k:ℤ) = 2*z := by
          have : q*(k:ℤ) = q*(2*z) := by rw [add_sub_cancel_left] at hz; linarith
          exact mul_left_cancel₀ q0.ne' this
        rcases k1.lt_or_eq with h3 | rfl
        · exact (par k h3).2 (by omega)
        · exact pare (by omega)
    · have := h.per x x1 (by omega); have t := h.per (x+q) (by omega) (by omega)
      rw [this, show β+x+q = β+(x+q) by ring, t]; congr 1; ring
    · have : ((H.C (τ+1)).filter fun x => β+((l/2:ℕ):ℤ)*(2*q) < x ∧ x ≤ β+L) ⊆ insert (β+l*q) ((H.C τ).filter fun x => β+l*q < x ∧ x ≤ β+L) := by
        intro x hx
        obtain ⟨y1, y2, y3⟩ := mem_filter.1 hx
        rw [mem_insert, mem_filter]
        rcases lt_trichotomy x (β+l*q) with h3 | h3 | h3
        · exfalso
          have : 0 ≤ ((l/2:ℕ):ℤ)*(2*q) := by positivity
          obtain ⟨k, k1, rfl⟩ := idx x (by omega) h3.le (sb y1)
          have k2 : k < l := by rcases k1.lt_or_eq with h4 | rfl
                                · exact h4
                                · omega
          have : ((k:ℤ)+1)*q ≤ l*q := mul_le_mul_of_nonneg_right (by exact_mod_cast k2) q0.le
          have e : ((k:ℤ)+1)*q = k*q+q := by ring
          have hl : l%2 = 1 := by by_contra hh; rw [show ((l%2:ℕ):ℤ) = 0 by omega] at lc; omega
          rw [show ((l%2:ℕ):ℤ) = 1 by omega] at lc; omega
        · exact Or.inl h3
        · exact Or.inr ⟨sb y1, h3, y3⟩
      exact (card_le_card this).trans ((card_insert_le _ _).trans (by have := h.tail; omega))
  · have stay : ∀ k : ℕ, k < l → β+k*q ∈ H.C (τ+1) := by
      intro k hk
      rcases k with _ | k
      · simpa using h1
      · by_contra hn
        have := ((st.2 _ (mem_coe.2 (mem (k+1) hk.le))).1 hn).1
        exact A ⟨by omega, (site k hk).1 this⟩
    by_cases c : β+l*q ∈ H.C (τ+1)
    · refine ⟨q, l, i, ⟨q0, h.i1, h.i2, h.len, fun x x1 x2 => ⟨fun hx => (h.uni x x1 x2).1 (sb hx), fun hx => ?_⟩, h.per, (card_le_card (filter_subset_filter _ sb)).trans h.tail⟩⟩
      obtain ⟨k, k1, rfl⟩ := idx x x1 x2 (mem_coe.1 ((h.uni x x1 x2).2 hx))
      rcases k1.lt_or_eq with h3 | rfl
      · exact stay k h3
      · exact c
    · have l0 : l ≠ 0 := by rintro rfl; exact c (by simpa using h1)
      have e : ((l-1:ℕ):ℤ)*q = l*q-q := by rw [show ((l-1:ℕ):ℤ) = l-1 by omega]; ring
      refine ⟨q, l-1, i, ⟨q0, h.i1, h.i2, by have := h.len; omega, fun x x1 x2 => ⟨fun hx => (h.uni x x1 (by omega)).1 (sb hx), fun hx => ?_⟩, fun x x1 x2 => h.per x x1 (by omega), (card_le_card fun x hx => ?_).trans h.tail⟩⟩
      · obtain ⟨k, k1, rfl⟩ := idx x x1 (by omega) (mem_coe.1 ((h.uni x x1 (by omega)).2 hx))
        rcases k1.lt_or_eq with h3 | rfl
        · exact stay k h3
        · omega
      · obtain ⟨y1, y2, y3⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨sb y1, ?_, y3⟩
        by_contra hn
        have : 0 ≤ ((l-1:ℕ):ℤ)*q := by positivity
        obtain ⟨k, k1, rfl⟩ := idx x (by omega) (by omega) (sb y1)
        rcases k1.lt_or_eq with h3 | rfl
        · have : ((k:ℤ)+1)*q ≤ l*q := mul_le_mul_of_nonneg_right (by exact_mod_cast h3) q0.le
          have e : ((k:ℤ)+1)*q = k*q+q := by ring
          omega
        · exact c y1
lemma inv_run {t j : ℕ} (htj : t ≤ j) (hj : j ≤ R) {β L q : ℤ} {l i : ℕ} (h : Inv H t β L q l i) (h1 : β ∈ H.C j) (h2 : β+L ∈ H.C j) : ∃ q l i, Inv H j β L q l i := by
  induction j, htj using Nat.le_induction with
  | base => exact ⟨q, l, i, h⟩
  | succ j hh ih =>
    have s := H.anti (Nat.le_succ j) hj
    obtain ⟨q, l, i, h'⟩ := ih (by omega) (s h1) (s h2)
    exact inv_step (by omega) h' h1 h2
end RP
