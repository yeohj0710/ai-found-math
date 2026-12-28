import RePairBound.Overlap.Runs

/-! Cuts between tokens, cubes and blocks. These are the proofs of the modules Windows, Cubes and Uniform for the new kind of run. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP.Ov
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
/-- internal cuts at time `t` -/
noncomputable def Run.I (H : Run w n R) (t : ℕ) : Finset ℤ := (H.C t).filter fun b => 0 < b ∧ b < n
lemma Run.nb {t : ℕ} (ht : t ≤ R) {b : ℤ} (hb : b ∈ H.I t) : ∃ a c, Adj (H.C t) a b ∧ Adj (H.C t) b c := by
  unfold Run.I at hb; rw [mem_filter] at hb
  obtain ⟨a, ha⟩ := H.pred ht hb.1 hb.2.1; obtain ⟨c, hc⟩ := H.succ ht hb.1 hb.2.2; exact ⟨a, c, ha, hc⟩
lemma Run.card_I {t : ℕ} (ht : t ≤ R) : (H.I t).card = H.E t := by
  have h : H.I t = (H.C t) \ {0, n} := by
    unfold Run.I; ext b; rw [mem_filter, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; have := H.sub ht h1; exact ⟨h1, by omega, by omega⟩
  have hs : ({0, n} : Finset ℤ) ⊆ H.C t := by
    intro a ha; rw [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl; exacts [(H.ends ht).1, (H.ends ht).2]
  rw [h, card_sdiff_of_subset hs, card_pair (by have := H.n1; omega)]; rfl
/-- a set of cuts of one type -/
lemma Run.type_bound {t : ℕ} (ht : t < R) {Q : Finset ℤ} (u v : List α) (hQ : ∀ b ∈ Q, ∃ a c, Adj (H.C t) a b ∧ Adj (H.C t) b c ∧ wd w a b = u ∧ wd w b c = v) : Q.card ≤ 2 * H.f t :=
  H.sites ht Q hQ
/-- three consecutive equal tokens of length `p` -/
def Cube (H : Run w n R) (t : ℕ) (a p : ℤ) : Prop := 0 < p ∧ Adj (H.C t) a (a+p) ∧ Adj (H.C t) (a+p) (a+2*p) ∧ Adj (H.C t) (a+2*p) (a+3*p) ∧ ∀ i, 0 ≤ i → i < 2*p → w (a+i) = w (a+i+p)
/-- the count is at most the number of cuts between tokens -/
lemma Run.q_le_E (H : Run w n R) {t : ℕ} (ht : t ≤ R) : H.q t ≤ H.E t := by
  rw [← H.card_I ht]
  refine card_le_card fun b hb => ?_
  obtain ⟨a, c, h1, h2, _⟩ := H.mem_P.1 hb
  have := (H.sub ht (mem_coe.1 h1.1)).1; have := h1.2.2.1; have := (H.sub ht (mem_coe.1 h2.2.1)).2; have := h2.2.2.1
  exact mem_filter.2 ⟨mem_coe.1 h1.2.1, by omega, by omega⟩
/-- periodic extension of the cuts and of the letters of a cube, placed at `k` -/
def Pt (H : Run w n R) (a p k : ℤ) (τ : ℕ) : Set ℤ := {i | a + (i-k) % p ∈ H.C τ}
lemma cube_raw {t : ℕ} {a p : ℤ} (hc : Cube H t a p) : ∀ i, 0 ≤ i → i < 3*p → w (a+i) = w (a + i%p) := by
  have := per_mod (L := 2*p) hc.1 hc.2.2.2.2; intro i h1 h2; exact this i h1 (by omega)
lemma cube_ag {t : ℕ} (ht : t ≤ R) {a p : ℤ} (hc : Cube H t a p) {τ : ℕ} (hτ : τ ≤ t) : ∀ x, 0 ≤ x → x ≤ 3*p → (a+x ∈ H.C τ ↔ a + x%p ∈ H.C τ) := by
  obtain ⟨p0, h1, h2, h3, h4⟩ := hc
  have ag := H.replay ht (a := a) (a' := a+p) (l := 2*p) (by omega) (fun i i1 i2 => by rw [h4 i i1 i2]; congr 1; ring) h1.1 h2.2.1 h1.2.1 (by rw [show a+p+2*p = a+3*p by ring]; exact h3.2.1) τ hτ
  have g : ∀ d, 0 ≤ d → d ≤ 2*p → (a+d ∈ H.C τ ↔ a+p+d ∈ H.C τ) := ag
  intro x x1 x2
  rcases lt_or_ge x p with c | c
  · rw [Int.emod_eq_of_lt x1 c]
  have e1 := g (x-p) (by omega) (by omega)
  rw [show a+p+(x-p) = a+x by ring] at e1
  rcases lt_or_ge x (2*p) with c' | c'
  · rw [← e1, show x % p = x - p by rw [← Int.sub_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)]
  have e2 := g (x-2*p) (by omega) (by omega)
  rw [show a+p+(x-2*p) = a+(x-p) by ring] at e2
  rcases lt_or_ge x (3*p) with c'' | c''
  · rw [← e1, ← e2, show x % p = x - 2*p by rw [← Int.sub_emod_right, ← Int.sub_emod_right]; rw [show x-p-p = x-2*p by ring]; exact Int.emod_eq_of_lt (by omega) (by omega)]
  · have e3 := g 0 le_rfl (by omega)
    obtain rfl : x = 3*p := by omega
    rw [← e1, ← e2, show 3*p-2*p = p by ring, show (3*p) % p = 0 from Int.mul_emod_left _ _, e3, add_zero]
lemma pstep {t : ℕ} (ht : t ≤ R) {a p : ℤ} (hc : Cube H t a p) (k : ℤ) {τ : ℕ} (hτ : τ < t) : Step (Wt w a p k) (Pt H a p k τ) (Pt H a p k (τ+1)) (H.x τ) (H.y τ) := by
  have p0 := hc.1
  refine ⟨fun i hi => H.anti (Nat.le_succ τ) (by omega) hi, fun b hb => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, e = (b-k)%p := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ Int.emod_nonneg _ p0.ne'
  have e1 : e < p := he ▸ Int.emod_lt_of_pos _ p0
  obtain ⟨b0, hb0⟩ : ∃ b0, b0 = b - p - e := ⟨_, rfl⟩
  have Agg : ∀ τ' ≤ t, Ag (H.C τ' : Set ℤ) (Pt H a p k τ') a b0 (3*p) := by
    intro τ' h d d1 d2
    have := cube_ag ht hc h d d1 d2
    show a+d ∈ H.C τ' ↔ a + (b0+d-k)%p ∈ H.C τ'
    rw [this, hb0, he, mod_shift]
  have raw : ∀ i, 0 ≤ i → i < 3*p → w (a+i) = Wt w a p k (b0+i) := by
    intro i i1 i2; unfold Wt; rw [cube_raw hc i i1 i2, hb0, he, mod_shift]
  have A0 := Agg τ (by omega); have A1 := Agg (τ+1) (by omega)
  have s := H.anti (show τ ≤ t by omega) ht
  have ca : a ∈ H.C τ := s hc.2.1.1
  have cb : a+3*p ∈ H.C τ := s hc.2.2.2.1.2.1
  have eb : b = b0 + (p+e) := by omega
  have ca' : b0 + 0 ∈ Pt H a p k τ := (A0 0 le_rfl (by omega)).1 (by rw [add_zero]; exact ca)
  have cb' : b0 + 3*p ∈ Pt H a p k τ := (A0 _ (by omega) le_rfl).1 cb
  have mb : a+(p+e) ∈ H.C τ := (A0 _ (by omega) (by omega)).2 (by rw [← eb]; exact hb)
  have key := (H.st τ (by omega)).2 _ (mem_coe.2 mb)
  have i1 := A1 (p+e) (by omega) (by omega)
  rw [eb, ← i1, key]
  constructor
  · rintro ⟨s1, s2⟩
    refine ⟨site_tr2 raw A0 le_rfl (by omega : 0 < p+e) (by omega) le_rfl (by rw [add_zero]; exact ca) cb s1, fun q hq => ?_⟩
    have q1 := hq.2.2.2 _ ca'; have q2 := hq.2.2.1
    have := adj_tr A0.symm (d1 := q-b0) (d2 := p+e) (by omega) (by omega) (by rwa [show b0+(q-b0) = q by ring])
    have := (A1 _ (by omega) (by omega)).1 (s2 _ this); rwa [show b0+(q-b0) = q by ring] at this
  · rintro ⟨s1, s2⟩
    refine ⟨site_tr2 (fun i i1 i2 => (raw i i1 i2).symm) A0.symm le_rfl (by omega : 0 < p+e) (by omega) le_rfl ca' cb' s1, fun q hq => ?_⟩
    have q1 := hq.2.2.2 _ (mem_coe.2 ca); have q2 := hq.2.2.1
    have := adj_tr A0 (d1 := q-a) (d2 := p+e) (by omega) (by omega) (by rwa [show a+(q-a) = q by ring])
    have := (A1 _ (by omega) (by omega)).2 (s2 _ this); rwa [show a+(q-a) = q by ring] at this
/-- two cubes with the same periodic row have the same letter word -/
lemma cube_uniq {t t' : ℕ} (h : t ≤ t') (ht : t' ≤ R) {a p a' q k k' : ℤ} (hc : Cube H t a p) (hc' : Cube H t' a' q) (hW : ∀ i, Wt w a p k i = Wt w a' q k' i) (hq : q < 2*p) :
    p = q ∧ Same w a a' p := by
  have p0 := hc.1; have q0 := hc'.1
  have key : ∀ τ ≤ t, ∃ σ, (∀ i, Wt w a p k (i+σ) = Wt w a p k i) ∧ ∀ i, i ∈ Pt H a p k τ ↔ i+σ ∈ Pt H a' q k' τ := by
    intro τ
    induction τ with
    | zero =>
      intro _
      refine ⟨0, by simp, fun i => ?_⟩
      have s1 := H.sub (by omega) (mem_coe.1 hc.2.1.1); have s2 := H.sub (by omega) (mem_coe.1 hc.2.2.2.1.2.1)
      have s3 := H.sub (by omega) (mem_coe.1 hc'.2.1.1); have s4 := H.sub (by omega) (mem_coe.1 hc'.2.2.2.1.2.1)
      have m1 := Int.emod_nonneg (i-k) p0.ne'; have m2 := Int.emod_lt_of_pos (i-k) p0
      have m3 := Int.emod_nonneg (i+0-k') q0.ne'; have m4 := Int.emod_lt_of_pos (i+0-k') q0
      show a+(i-k)%p ∈ H.C 0 ↔ a'+(i+0-k')%q ∈ H.C 0
      rw [H.C0, mem_Icc, mem_Icc]; omega
    | succ τ ih =>
      intro hτ
      obtain ⟨σ, h1, h2⟩ := ih (by omega)
      have g := pstep ht hc' k' (τ := τ) (by omega)
      have e : Wt w a' q k' = Wt w a p k := funext fun i => (hW i).symm
      rw [e] at g
      have c0 : k ∈ Pt H a p k τ := by
        show a+(k-k)%p ∈ H.C τ; rw [sub_self, Int.zero_emod, add_zero]; exact H.anti (by omega) (by omega) (mem_coe.1 hc.2.1.1)
      refine lockstep p0 (fun i => ?_) (fun i => ?_) c0 h1 h2 (pstep (by omega) hc k (by omega)) g
      · unfold Wt; rw [show i+p-k = i-k+p by ring, Int.add_emod_right]
      · show a+(i+p-k)%p ∈ H.C τ ↔ a+(i-k)%p ∈ H.C τ; rw [show i+p-k = i-k+p by ring, Int.add_emod_right]
  obtain ⟨σ, h1, h2⟩ := key t le_rfl
  have only : ∀ i, i ∈ Pt H a p k t → (i-k)%p = 0 := by
    intro i hi
    have := hc.2.1.2.2.2 _ (mem_coe.2 hi)
    have m1 := Int.emod_nonneg (i-k) p0.ne'; have m2 := Int.emod_lt_of_pos (i-k) p0; omega
  have s := H.anti h ht
  have g1 : k'-σ ∈ Pt H a p k t := (h2 _).2 (by
    show a'+(k'-σ+σ-k')%q ∈ H.C t; rw [show k'-σ+σ-k' = 0 by ring, Int.zero_emod, add_zero]; exact s hc'.2.1.1)
  have g2 : k'+q-σ ∈ Pt H a p k t := (h2 _).2 (by
    show a'+(k'+q-σ+σ-k')%q ∈ H.C t; rw [show k'+q-σ+σ-k' = q by ring, Int.emod_self, add_zero]; exact s hc'.2.1.1)
  have r1 := Int.dvd_of_emod_eq_zero (only _ g1); have r2 := Int.dvd_of_emod_eq_zero (only _ g2)
  have r3 : p ∣ q := by have := dvd_sub r2 r1; rwa [show k'+q-σ-k-(k'-σ-k) = q by ring] at this
  obtain ⟨z, hz⟩ := r3
  have z1 : z = 1 := by
    have : 0 < z := by by_contra hn; have : p*z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p0.le (by omega); omega
    have : z < 2 := by by_contra hn; have : p*2 ≤ p*z := mul_le_mul_of_nonneg_left (by omega) p0.le; omega
    omega
  have pq : p = q := by rw [hz, z1, mul_one]
  refine ⟨pq, fun i i1 i2 => ?_⟩
  have u1 := hW (k'+i)
  have u2 := h1 (k'-σ+i)
  rw [show k'-σ+i+σ = k'+i by ring] at u2
  obtain ⟨c, hc⟩ := r1
  have e1 : (k'+i-k')%q = i := by rw [show k'+i-k' = i by ring]; exact Int.emod_eq_of_lt i1 (by omega)
  have e2 : (k'-σ+i-k)%p = i := by rw [show k'-σ+i-k = i+p*c by omega, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt i1 i2
  rw [u2] at u1; unfold Wt at u1; rw [e1, e2] at u1; exact u1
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
end RP.Ov
