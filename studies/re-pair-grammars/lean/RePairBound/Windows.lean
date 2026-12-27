import RePairBound.Runs

/-! What is used of a grammar, the first estimate, common cuts and the last rule with three common cuts (sections 3 and 5). -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*}
/-- what is used of a grammar: variables, the offsets at which they occur, the joins of their rules and the references to other variables.
There are at most `G` joins and at most `G` references. -/
structure Hier (w : ℤ → α) (n : ℤ) (G : ℕ) where
  V : Type
  fin : Fintype V
  len : V → ℤ
  Occ : V → Set ℤ
  root : V
  joins : V → Finset ℤ
  refs : V → Finset (ℤ × V)
  rk : V → ℕ
  root0 : 0 ∈ Occ root
  rootn : len root = n
  occ : ∀ v, ∀ o ∈ Occ v, 0 ≤ o ∧ o + len v ≤ n
  raw : ∀ v, ∀ o ∈ Occ v, ∀ o' ∈ Occ v, Same w o o' (len v)
  ref : ∀ v, ∀ r ∈ refs v, 0 ≤ r.1 ∧ r.1 + len r.2 ≤ len v ∧ rk r.2 < rk v ∧ ∀ o ∈ Occ v, o + r.1 ∈ Occ r.2
  cover : ∀ v d1 d2, 0 ≤ d1 → d2 ≤ len v → d1 + 2 ≤ d2 → (∃ q ∈ joins v, d1 < q ∧ q < d2) ∨ ∃ r ∈ refs v, r.1 ≤ d1 ∧ d2 ≤ r.1 + len r.2
  totj : ∑ v, (joins v).card ≤ G
  totr : ∑ v, (refs v).card ≤ G
  G1 : 1 ≤ G
attribute [instance] Hier.fin
lemma card_fib {ι κ : Type*} (Q : Finset ι) (K : Finset κ) (k : ι → κ) (M : ℕ) (h1 : ∀ b ∈ Q, k b ∈ K) (h2 : ∀ x ∈ K, ∀ Q' ⊆ Q, (∀ b ∈ Q', k b = x) → Q'.card ≤ M) : Q.card ≤ K.card * M := by
  rw [card_eq_sum_card_fiberwise h1, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x hx => h2 x hx _ (filter_subset _ _) fun b hb => (mem_filter.1 hb).2
section
variable {w : ℤ → α} {n : ℤ} {R G : ℕ} (H : Run w n R) (B : Hier w n G)
/-- every factor of length at least two crosses a join -/
lemma Hier.factor {a c : ℤ} (h0 : 0 ≤ a) (h1 : c ≤ n) (h2 : a + 2 ≤ c) : ∃ v, ∃ o ∈ B.Occ v, ∃ q ∈ B.joins v, o ≤ a ∧ c ≤ o + B.len v ∧ a < o + q ∧ o + q < c := by
  have key : ∀ k v, B.rk v = k → ∀ o ∈ B.Occ v, o ≤ a → c ≤ o + B.len v → ∃ v, ∃ o ∈ B.Occ v, ∃ q ∈ B.joins v, o ≤ a ∧ c ≤ o + B.len v ∧ a < o + q ∧ o + q < c := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv o ho o1 o2
      rcases B.cover v (a-o) (c-o) (by omega) (by omega) (by omega) with ⟨q, hq, q1, q2⟩ | ⟨r, hr, r1, r2⟩
      · exact ⟨v, o, ho, q, hq, o1, o2, by omega, by omega⟩
      · obtain ⟨s1, s2, s3, s4⟩ := B.ref v r hr
        exact ih _ (by omega) r.2 rfl _ (s4 o ho) (by omega) (by omega)
  exact key _ B.root rfl 0 B.root0 h0 (by rw [B.rootn]; omega)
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

include B in
theorem first {j K : ℕ} (hj : j < R) (hK : 1 ≤ K) : (K:ℤ) * H.E j ≤ 2 * n + 2 * G * K^3 * H.f j := by
  classical
  have hE := H.card_I hj.le
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℤ, ∀ b ∈ H.I j, Adj (H.C j) (a b) b := by
    have : ∀ b ∈ H.I j, ∃ a, Adj (H.C j) a b := fun b hb => by obtain ⟨a, c, h, _⟩ := H.nb hj.le hb; exact ⟨a, h⟩
    choose! a ha using this; exact ⟨a, ha⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℤ, ∀ b ∈ H.I j, Adj (H.C j) b (c b) := by
    have : ∀ b ∈ H.I j, ∃ a, Adj (H.C j) b a := fun b hb => by obtain ⟨a, c, _, h⟩ := H.nb hj.le hb; exact ⟨c, h⟩
    choose! a ha using this; exact ⟨a, ha⟩
  have sp := card_filter_add_card_filter_not (s := H.I j) (fun b => (K:ℤ) < c b - a b)
  -- long pairs
  have long : (K:ℤ) * ((H.I j).filter fun b => (K:ℤ) < c b - a b).card ≤ 2 * n := by
    obtain ⟨D, d1, d2, d3⟩ := H.half (t := j) ((H.I j).filter fun b => (K:ℤ) < c b - a b) (fun b hb => (mem_filter.1 (mem_filter.1 hb).1).1)
    have inj : (D ×ˢ range K).card ≤ (Ico (0:ℤ) n).card := by
      refine card_le_card_of_injOn (fun p => a p.1 + p.2) ?_ ?_
      · rintro ⟨b, i⟩ hp
        rw [mem_coe, mem_product, mem_range] at hp
        have h1 := mem_filter.1 (d1 hp.1)
        have h2 := ha b h1.1; have h3 := hc b h1.1
        have h4 := (H.sub hj.le (mem_coe.1 h2.1)).1; have h5 := (H.sub hj.le (mem_coe.1 h3.2.1)).2
        rw [mem_coe, mem_Ico]; have := hp.2; simp only at this h1 ⊢; omega
      · rintro ⟨b, i⟩ hp ⟨b', i'⟩ hp' h
        rw [mem_coe, mem_product, mem_range] at hp hp'
        have h1 := mem_filter.1 (d1 hp.1); have h1' := mem_filter.1 (d1 hp'.1)
        have h2 := ha b h1.1; have h3 := hc b h1.1; have h2' := ha b' h1'.1; have h3' := hc b' h1'.1
        have q := hp.2; have q' := hp'.2; have k := h1.2; have k' := h1'.2
        simp only at h q q' h2 h3 h2' h3' k k'
        have sepa : ∀ b ∈ D, ∀ b' ∈ D, b < b' → c b ≤ a b' := by
          intro b hb b' hb' hlt
          have h1 := (mem_filter.1 (d1 hb)).1; have h1' := (mem_filter.1 (d1 hb')).1
          have h2 := ha b h1; have h3 := hc b h1; have h2' := ha b' h1'
          have n1 := d3 b hb b' hb'
          rcases h2'.2.2.2 b h2.2.1 with h4 | h4
          · rcases h3.2.2.2 (a b') h2'.1 with h5 | h5
            · have : a b' = b := by omega
              rw [← this] at n1; rw [this] at n1; rw [this] at h2'; exact absurd h2' n1
            · exact h5
          · omega
        have eb : b = b' := by
          rcases lt_trichotomy b b' with h6 | h6 | h6
          · have := sepa b hp.1 b' hp'.1 h6; omega
          · exact h6
          · have := sepa b' hp'.1 b hp.1 h6; omega
        subst eb; simp only [Prod.mk.injEq, true_and]; omega
    rw [card_product, card_range, Int.card_Ico] at inj
    have hn := H.n1
    have : (D.card * K : ℤ) ≤ n := by
      have : ((D.card * K : ℕ) : ℤ) ≤ ((n-0).toNat : ℤ) := by exact_mod_cast inj
      push_cast at this; omega
    have h6 : ((((H.I j).filter fun b => (K:ℤ) < c b - a b).card : ℕ) : ℤ) ≤ 2 * D.card := by exact_mod_cast d2
    nlinarith
  -- short pairs
  have short : ((H.I j).filter fun b => ¬ (K:ℤ) < c b - a b).card ≤ (G * K^2) * (2 * H.f j) := by
    have ex : ∀ b ∈ (H.I j).filter (fun b => ¬ (K:ℤ) < c b - a b), ∃ k : (Σ v : B.V, ℤ) × (ℕ × ℕ), k ∈ (univ.sigma B.joins) ×ˢ (range K ×ˢ range K) ∧
        ∃ o ∈ B.Occ k.1.1, o ≤ a b ∧ c b ≤ o + B.len k.1.1 ∧ a b + k.2.1 + 1 = o + k.1.2 ∧ o + k.1.2 + k.2.2 + 1 = c b := by
      intro b hb
      have h1 := mem_filter.1 hb
      have h2 := ha b h1.1; have h3 := hc b h1.1
      have h4 := (H.sub hj.le (mem_coe.1 h2.1)).1; have h5 := (H.sub hj.le (mem_coe.1 h3.2.1)).2
      have h6 := h2.2.2.1; have h7 := h3.2.2.1
      obtain ⟨v, o, ho, q, hq, q1, q2, q3, q4⟩ := B.factor h4 h5 (by omega)
      have h8 := h1.2
      refine ⟨⟨⟨v, q⟩, ((o+q-a b-1).toNat, (c b-o-q-1).toNat)⟩, ?_, o, ho, q1, q2, ?_, ?_⟩
      · rw [mem_product, mem_product, mem_sigma, mem_range, mem_range]; exact ⟨⟨mem_univ _, hq⟩, by simp only; omega, by simp only; omega⟩
      · simp only; omega
      · simp only; omega
    haveI : Nonempty ((Σ v : B.V, ℤ) × (ℕ × ℕ)) := ⟨⟨⟨B.root, 0⟩, 0, 0⟩⟩
    choose! k hk hk2 using ex
    refine (card_fib _ _ k (2 * H.f j) hk fun x hx Q' hQ' hx' => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · by_cases ne : Q'.Nonempty
      · obtain ⟨b0, hb0⟩ := ne
        refine H.type_bound hj (wd w (a b0) b0) (wd w b0 (c b0)) fun b hb => ?_
        have g0 : _ ∧ _ := ⟨hQ' hb0, hx' b0 hb0⟩; have g : _ ∧ _ := ⟨hQ' hb, hx' b hb⟩
        have i0 := (mem_filter.1 g0.1).1; have i := (mem_filter.1 g.1).1
        obtain ⟨o0, r0, s0, t0, u0, v0⟩ := hk2 b0 g0.1
        obtain ⟨o, r, s, t, u, v⟩ := hk2 b g.1
        rw [g0.2] at r0 t0 u0 v0; rw [g.2] at r t u v
        have p := ha b i; have p' := hc b i; have p0 := ha b0 i0; have p0' := hc b0 i0
        have l1 := p.2.2.1; have l2 := p'.2.2.1; have l3 := p0.2.2.1; have l4 := p0'.2.2.1
        have raw := (B.raw _ o0 r0 o r).sub (p := a b0 - o0) (m := c b0 - a b0) (by omega) (by omega)
        rw [show o0 + (a b0 - o0) = a b0 by ring, show o + (a b0 - o0) = a b by omega] at raw
        have ag := H.replay (T := j) hj.le (by omega) raw p0.1 (by rw [show a b0 + (c b0 - a b0) = c b0 by ring]; exact p0'.2.1) p.1 (by rw [show a b + (c b0 - a b0) = c b by omega]; exact p'.2.1) j le_rfl
        have e : a b + (b0 - a b0) = b := by
          have h1 := (ag (b0 - a b0) (by omega) (by omega)).1 (by rw [show a b0 + (b0 - a b0) = b0 by ring]; exact p0.2.1)
          have h2 := p.2.2.2 _ h1; have h3 := p'.2.2.2 _ h1; omega
        refine ⟨a b, c b, p, p', ?_, ?_⟩
        · rw [wd_eq l1.le l3.le]; refine ⟨by omega, fun i i1 i2 => (raw i i1 (by omega)).symm⟩
        · rw [wd_eq l2.le l4.le]; refine ⟨by omega, fun i i1 i2 => ?_⟩
          have := (raw (b0 - a b0 + i) (by omega) (by omega)).symm
          rwa [show a b + (b0 - a b0 + i) = b + i by omega, show a b0 + (b0 - a b0 + i) = b0 + i by ring] at this
      · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
    · rw [card_product, card_product, card_sigma, card_range, ← sq]; exact Nat.mul_le_mul_right _ B.totj
  have h1 : (((H.I j).filter fun b => ¬ (K:ℤ) < c b - a b).card : ℤ) ≤ G * K^2 * (2 * H.f j) := by exact_mod_cast short
  have h2 : (H.E j : ℤ) = ((H.I j).filter fun b => (K:ℤ) < c b - a b).card + ((H.I j).filter fun b => ¬ (K:ℤ) < c b - a b).card := by rw [← hE]; exact_mod_cast sp.symm
  rw [h2]
  have := mul_le_mul_of_nonneg_left h1 (show (0:ℤ) ≤ K by positivity)
  nlinarith
/-! ### Common cuts -/
def Com (t : ℕ) (v : B.V) : Set ℤ := {d | 0 ≤ d ∧ d ≤ B.len v ∧ ∀ o ∈ B.Occ v, o + d ∈ H.C t}
lemma com_anti {s t : ℕ} (h : s ≤ t) (ht : t ≤ R) {v : B.V} : Com H B t v ⊆ Com H B s v := fun d hd => ⟨hd.1, hd.2.1, fun o ho => H.anti h ht (hd.2.2 o ho)⟩
lemma com_ag {t : ℕ} (ht : t ≤ R) {v : B.V} {d1 d2 : ℤ} (h1 : d1 ∈ Com H B t v) (h2 : d2 ∈ Com H B t v) {o o' : ℤ} (ho : o ∈ B.Occ v) (ho' : o' ∈ B.Occ v) {s : ℕ} (hs : s ≤ t) {d : ℤ} (hd : d1 ≤ d) (hd' : d ≤ d2) :
    o + d ∈ H.C s ↔ o' + d ∈ H.C s := by
  have raw := (B.raw v o ho o' ho').sub (p := d1) (m := d2-d1) h1.1 (by have := h2.2.1; omega)
  have := H.replay ht (by omega) raw (h1.2.2 o ho) (by rw [show o+d1+(d2-d1) = o+d2 by ring]; exact h2.2.2 o ho) (h1.2.2 o' ho') (by rw [show o'+d1+(d2-d1) = o'+d2 by ring]; exact h2.2.2 o' ho') s hs (d-d1) (by omega) (by omega)
  rw [show o+d1+(d-d1) = o+d by ring, show o'+d1+(d-d1) = o'+d by ring] at this; exact this
lemma com_conv {t : ℕ} (ht : t ≤ R) {v : B.V} {d1 d2 d : ℤ} (h1 : d1 ∈ Com H B t v) (h2 : d2 ∈ Com H B t v) {o : ℤ} (ho : o ∈ B.Occ v) (hd : d1 ≤ d) (hd' : d ≤ d2) (h : o + d ∈ H.C t) : d ∈ Com H B t v :=
  ⟨by have := h1.1; omega, by have := h2.2.1; omega, fun o' ho' => (com_ag H B ht h1 h2 ho ho' le_rfl hd hd').1 h⟩
lemma com_zero {v : B.V} {d : ℤ} (h1 : 0 ≤ d) (h2 : d ≤ B.len v) : d ∈ Com H B 0 v := by
  refine ⟨h1, h2, fun o ho => ?_⟩
  have := B.occ v o ho; rw [H.C0, mem_Icc]; omega
/-- the cut at offset `d` of `v` and its two neighbours are common -/
structure Win (j : ℕ) (v : B.V) (o d1 d d2 : ℤ) : Prop where
  ho : o ∈ B.Occ v
  c1 : d1 ∈ Com H B j v
  c0 : d ∈ Com H B j v
  c2 : d2 ∈ Com H B j v
  a1 : Adj (H.C j) (o+d1) (o+d)
  a2 : Adj (H.C j) (o+d) (o+d2)
variable {H B}
lemma Win.lt {j : ℕ} {v : B.V} {o d1 d d2 : ℤ} (h : Win H B j v o d1 d d2) : d1 < d ∧ d < d2 := by
  have := h.a1.2.2.1; have := h.a2.2.2.1; omega
lemma Win.tr {j : ℕ} (hj : j ≤ R) {v : B.V} {o d1 d d2 : ℤ} (h : Win H B j v o d1 d d2) {o' : ℤ} (ho' : o' ∈ B.Occ v) : Win H B j v o' d1 d d2 := by
  have l := h.lt
  refine ⟨ho', h.c1, h.c0, h.c2, ⟨h.c1.2.2 _ ho', h.c0.2.2 _ ho', by omega, fun c hc => ?_⟩, ⟨h.c0.2.2 _ ho', h.c2.2.2 _ ho', by omega, fun c hc => ?_⟩⟩
  · by_contra hn
    have := (com_ag H B hj h.c1 h.c2 ho' h.ho le_rfl (d := c-o') (by omega) (by omega)).1 (by rwa [show o'+(c-o') = c by ring])
    have := h.a1.2.2.2 _ this; omega
  · by_contra hn
    have := (com_ag H B hj h.c1 h.c2 ho' h.ho le_rfl (d := c-o') (by omega) (by omega)).1 (by rwa [show o'+(c-o') = c by ring])
    have := h.a2.2.2.2 _ this; omega
lemma Win.uniq {j : ℕ} (hj : j ≤ R) {v : B.V} {o o' d1 d d2 d1' d2' : ℤ} (h : Win H B j v o d1 d d2) (h' : Win H B j v o' d1' d d2') : d1 = d1' ∧ d2 = d2' := by
  have g := h'.tr hj h.ho
  have := h.a1.left g.a1; have := h.a2.right g.a2; omega
/-- two windows of one variable, one to the left of the other -/
lemma Win.order {j : ℕ} (hj : j ≤ R) {v : B.V} {o o' d1 d d2 e1 e e2 : ℤ} (h : Win H B j v o d1 d d2) (h' : Win H B j v o' e1 e e2) (hlt : d < e) : d ≤ e1 ∧ d2 ≤ e := by
  have g := h'.tr hj h.ho
  have l := h.lt; have l' := h'.lt
  constructor
  · have := g.a1.2.2.2 _ h.a1.2.1; omega
  · have := h.a2.2.2.2 _ g.a1.2.1; omega
/-- cuts at one offset of a variable -/
lemma off_bound {j : ℕ} (hj : j < R) (v : B.V) (d : ℤ) (Q : Finset ℤ) (hQ : ∀ b ∈ Q, ∃ o d1 d2, b = o + d ∧ Win H B j v o d1 d d2) : Q.card ≤ 2 * H.f j := by
  by_cases ne : Q.Nonempty
  · obtain ⟨b0, hb0⟩ := ne
    obtain ⟨o0, e1, e2, rfl, W0⟩ := hQ b0 hb0
    refine H.type_bound hj (wd w (o0+e1) (o0+d)) (wd w (o0+d) (o0+e2)) fun b hb => ?_
    obtain ⟨o, d1, d2, rfl, W⟩ := hQ b hb
    obtain ⟨rfl, rfl⟩ := W.uniq hj.le W0
    have l := W.lt
    have raw := B.raw v o W.ho o0 W0.ho
    have h1 := W.c1.1; have h2 := W.c2.2.1
    refine ⟨_, _, W.a1, W.a2, ?_, ?_⟩
    · rw [wd_eq (by omega) (by omega)]; refine ⟨by ring, ?_⟩
      have := raw.sub (p := d1) (m := o+d-(o+d1)) h1 (by omega); exact this
    · rw [wd_eq (by omega) (by omega)]; refine ⟨by ring, ?_⟩
      have := raw.sub (p := d) (m := o+d2-(o+d)) (by omega) (by omega); exact this
  · rw [not_nonempty_iff_eq_empty] at ne; rw [ne]; simp
/-- the last rule in which the three cuts are common -/
theorem descend {j : ℕ} (hj : j ≤ R) {b : ℤ} (hb : b ∈ H.I j) : ∃ v o d1 d d2, b = o + d ∧ Win H B j v o d1 d d2 ∧
    ((∃ q ∈ B.joins v, d1 < q ∧ q < d2) ∨ ∃ r ∈ B.refs v, r.1 ≤ d1 ∧ d2 ≤ r.1 + B.len r.2 ∧ ¬ (d1 - r.1 ∈ Com H B j r.2 ∧ d - r.1 ∈ Com H B j r.2 ∧ d2 - r.1 ∈ Com H B j r.2)) := by
  have key : ∀ k v, B.rk v = k → ∀ o d1 d d2, b = o + d → Win H B j v o d1 d d2 → ∃ v o d1 d d2, b = o + d ∧ Win H B j v o d1 d d2 ∧
      ((∃ q ∈ B.joins v, d1 < q ∧ q < d2) ∨ ∃ r ∈ B.refs v, r.1 ≤ d1 ∧ d2 ≤ r.1 + B.len r.2 ∧ ¬ (d1 - r.1 ∈ Com H B j r.2 ∧ d - r.1 ∈ Com H B j r.2 ∧ d2 - r.1 ∈ Com H B j r.2)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv o d1 d d2 e W
      have l := W.lt
      rcases B.cover v d1 d2 W.c1.1 W.c2.2.1 (by omega) with hq | ⟨r, hr, r1, r2⟩
      · exact ⟨v, o, d1, d, d2, e, W, Or.inl hq⟩
      · by_cases hc : d1 - r.1 ∈ Com H B j r.2 ∧ d - r.1 ∈ Com H B j r.2 ∧ d2 - r.1 ∈ Com H B j r.2
        · obtain ⟨s1, s2, s3, s4⟩ := B.ref v r hr
          refine ih _ (by omega) r.2 rfl (o+r.1) (d1-r.1) (d-r.1) (d2-r.1) (by omega) ⟨s4 o W.ho, hc.1, hc.2.1, hc.2.2, ?_, ?_⟩
          · rw [show o+r.1+(d1-r.1) = o+d1 by ring, show o+r.1+(d-r.1) = o+d by ring]; exact W.a1
          · rw [show o+r.1+(d2-r.1) = o+d2 by ring, show o+r.1+(d-r.1) = o+d by ring]; exact W.a2
        · exact ⟨v, o, d1, d, d2, e, W, Or.inr ⟨r, hr, r1, r2, hc⟩⟩
  obtain ⟨a, c, ha, hc⟩ := H.nb hj hb
  have s1 := H.sub hj (mem_coe.1 ha.1); have s2 := H.sub hj (mem_coe.1 hc.2.1); have s3 := H.sub hj (mem_coe.1 hc.1)
  have only : ∀ o ∈ B.Occ B.root, o = 0 := fun o ho => by have := B.occ _ o ho; rw [B.rootn] at this; omega
  have mk : ∀ d, d ∈ H.C j → d ∈ Com H B j B.root := fun d hd => ⟨(H.sub hj hd).1, by rw [B.rootn]; exact (H.sub hj hd).2, fun o ho => by rw [only o ho, zero_add]; exact hd⟩
  exact key _ B.root rfl 0 a b c (by ring) ⟨B.root0, mk _ ha.1, mk _ hc.1, mk _ hc.2.1, by rw [zero_add, zero_add]; exact ha, by rw [zero_add, zero_add]; exact hc⟩
end
end RP
