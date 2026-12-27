import Mathlib

/-! A run of pair replacements seen as a shrinking set of cuts. Replay between surviving cuts, and the largest count never increases (section 3 of the paper). -/

open Finset
set_option linter.all false
namespace RP
variable {α : Type*}
/-- the letters at positions `a, ..., b-1` -/
def wd (w : ℤ → α) (a b : ℤ) : List α := List.ofFn fun i : Fin (b-a).toNat => w (a+i)
def Same (w : ℤ → α) (a a' l : ℤ) : Prop := ∀ i, 0 ≤ i → i < l → w (a+i) = w (a'+i)
lemma Same.symm {w : ℤ → α} {a a' l : ℤ} (h : Same w a a' l) : Same w a' a l := fun i h1 h2 => (h i h1 h2).symm
lemma Same.trans {w : ℤ → α} {a a' a'' l : ℤ} (h : Same w a a' l) (h' : Same w a' a'' l) : Same w a a'' l := fun i h1 h2 => (h i h1 h2).trans (h' i h1 h2)
lemma Same.sub {w : ℤ → α} {a a' l : ℤ} (h : Same w a a' l) {p m : ℤ} (hp : 0 ≤ p) (hm : p + m ≤ l) : Same w (a+p) (a'+p) m := by
  intro i h1 h2; have := h (p+i) (by omega) (by omega); rwa [← add_assoc, ← add_assoc] at this
lemma Same.refl {w : ℤ → α} {a l : ℤ} : Same w a a l := fun i _ _ => rfl
lemma wd_eq {w : ℤ → α} {a b a' b' : ℤ} (h : a ≤ b) (h' : a' ≤ b') : wd w a b = wd w a' b' ↔ b - a = b' - a' ∧ Same w a a' (b-a) := by
  unfold wd
  constructor
  · intro e
    have e1 := congrArg List.length e
    rw [List.length_ofFn, List.length_ofFn] at e1
    have e2 : b - a = b' - a' := by omega
    refine ⟨e2, fun i h1 h2 => ?_⟩
    have := congrArg (fun l => l[i.toNat]?) e
    simp only [List.getElem?_ofFn] at this
    rw [dif_pos (by omega), dif_pos (by omega)] at this
    have := Option.some.inj this
    simpa [Int.toNat_of_nonneg h1] using this
  · rintro ⟨e, s⟩
    have : (b-a).toNat = (b'-a').toNat := by omega
    refine List.ext_getElem (by simp [this]) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn]
    rw [List.length_ofFn] at h1
    exact s i (by omega) (by omega)
/-- consecutive elements -/
def Adj (S : Set ℤ) (a b : ℤ) : Prop := a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ c ∈ S, c ≤ a ∨ b ≤ c
/-- the cut `b` lies between a token `x` and a token `y` -/
def Site (w : ℤ → α) (S : Set ℤ) (x y : List α) (b : ℤ) : Prop := ∃ a c, Adj S a b ∧ Adj S b c ∧ wd w a b = x ∧ wd w b c = y
/-- one scan from the left: a cut is removed when it is a site and the cut before it stays -/
def Step (w : ℤ → α) (S S' : Set ℤ) (x y : List α) : Prop := S' ⊆ S ∧ ∀ b ∈ S, (b ∉ S' ↔ Site w S x y b ∧ ∀ a, Adj S a b → a ∈ S')
lemma Adj.left {S : Set ℤ} {a a' b : ℤ} (h : Adj S a b) (h' : Adj S a' b) : a = a' := by
  have h1 := h.2.2.2 a' h'.1; have h2 := h'.2.2.2 a h.1; have h3 := h.2.2.1; have h4 := h'.2.2.1; omega
lemma Adj.right {S : Set ℤ} {a b b' : ℤ} (h : Adj S a b) (h' : Adj S a b') : b = b' := by
  have h1 := h.2.2.2 b' h'.2.1; have h2 := h'.2.2.2 b h.2.1; have h3 := h.2.2.1; have h4 := h'.2.2.1; omega
lemma Adj.of_sub {S S' : Set ℤ} (hs : S' ⊆ S) {a b : ℤ} (h : Adj S a b) (ha : a ∈ S') (hb : b ∈ S') : Adj S' a b := ⟨ha, hb, h.2.2.1, fun c hc => h.2.2.2 c (hs hc)⟩
section agree
variable {w : ℤ → α} {S S1 S' S1' : Set ℤ} {x y : List α} {a a' l : ℤ}
def Ag (S S1 : Set ℤ) (a a' l : ℤ) : Prop := ∀ d, 0 ≤ d → d ≤ l → (a+d ∈ S ↔ a'+d ∈ S1)
lemma Ag.symm (h : Ag S S1 a a' l) : Ag S1 S a' a l := fun d h1 h2 => (h d h1 h2).symm
lemma adj_tr (ag : Ag S S1 a a' l) {d1 d2 : ℤ} (h1 : 0 ≤ d1) (h2 : d2 ≤ l) (h : Adj S (a+d1) (a+d2)) : Adj S1 (a'+d1) (a'+d2) := by
  obtain ⟨p, q, r, s⟩ := h
  refine ⟨(ag _ h1 (by omega)).1 p, (ag _ (by omega) h2).1 q, by omega, fun c hc => ?_⟩
  by_contra hn
  have := s (a+(c-a')) ((ag _ (by omega) (by omega)).2 (by rwa [show a'+(c-a') = c by ring]))
  omega
lemma site_tr (raw : Same w a a' l) (ag : Ag S S1 a a' l) {d0 d e : ℤ} (h0 : 0 ≤ d0) (h1 : d0 < d) (h2 : d < e) (h3 : e ≤ l) (c0 : a+d0 ∈ S) (c1 : a+e ∈ S)
    (h : Site w S x y (a+d)) : Site w S1 x y (a'+d) := by
  obtain ⟨p, q, hp, hq, e1, e2⟩ := h
  have p1 := hp.2.2.2 _ c0; have p2 := hp.2.2.1
  have q1 := hq.2.2.2 _ c1; have q2 := hq.2.2.1
  have hp' := adj_tr ag (d1 := p-a) (d2 := d) (by omega) (by omega) (by rwa [show a+(p-a) = p by ring])
  have hq' := adj_tr ag (d1 := d) (d2 := q-a) (by omega) (by omega) (by rwa [show a+(q-a) = q by ring])
  refine ⟨_, _, hp', hq', ?_, ?_⟩
  · rw [← e1, wd_eq (by omega) (by omega)]
    refine ⟨by ring, ?_⟩
    have := (raw.sub (p := p-a) (m := d-(p-a)) (by omega) (by omega)).symm
    rw [show a+(p-a) = p by ring] at this
    intro i i1 i2; exact this i i1 (by omega)
  · rw [← e2, wd_eq (by omega) (by omega)]
    refine ⟨by ring, ?_⟩
    have := (raw.sub (p := d) (m := q-a-d) (by omega) (by omega)).symm
    intro i i1 i2; exact this i i1 (by omega)
lemma step_agree (h : Step w S S' x y) (h1 : Step w S1 S1' x y) (raw : Same w a a' l) (ag : Ag S S1 a a' l) {e0 : ℤ} (he : 0 ≤ e0) (he' : e0 ≤ l) (c0 : a+e0 ∈ S)
    (st : a+e0 ∈ S' ↔ a'+e0 ∈ S1') : ∀ d, e0 ≤ d → (d = e0 ∨ ∃ e, d < e ∧ e ≤ l ∧ a+e ∈ S) → (a+d ∈ S' ↔ a'+d ∈ S1') := by
  have key : ∀ k : ℕ, ((e0+k = e0 ∨ ∃ e, e0+k < e ∧ e ≤ l ∧ a+e ∈ S) → (a+(e0+k) ∈ S' ↔ a'+(e0+k) ∈ S1')) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rintro (h0 | ⟨e, e1, e2, e3⟩)
      · have : (k:ℤ) = 0 := by omega
        rw [this, add_zero]; exact st
      by_cases k0 : k = 0
      · subst k0; simpa using st
      have hd : e0 + (k:ℤ) ≤ l := by omega
      by_cases hc : a+(e0+k) ∈ S
      · have hc' := (ag _ (by omega) hd).1 hc
        have c0' := (ag _ he he').1 c0
        have e3' := (ag _ (by omega) e2).1 e3
        have i1 := h.2 _ hc; have i2 := h1.2 _ hc'
        have eq : (Site w S x y (a+(e0+k)) ∧ ∀ p, Adj S p (a+(e0+k)) → p ∈ S') ↔ (Site w S1 x y (a'+(e0+k)) ∧ ∀ p, Adj S1 p (a'+(e0+k)) → p ∈ S1') := by
          constructor
          · rintro ⟨s1, s2⟩
            refine ⟨site_tr raw ag he (by omega) e1 e2 c0 e3 s1, fun p hp => ?_⟩
            have p1 := hp.2.2.2 _ c0'; have p2 := hp.2.2.1
            have t := adj_tr ag.symm (d1 := p-a') (d2 := e0+k) (by omega) hd (by rwa [show a'+(p-a') = p by ring])
            have q := (ih (p-a'-e0).toNat (by omega) (Or.inr ⟨e0+k, by omega, hd, hc⟩)).1 (by
              rw [show e0 + ((p-a'-e0).toNat:ℤ) = p-a' by omega]; exact s2 _ t)
            rwa [show a' + (e0 + ((p-a'-e0).toNat:ℤ)) = p by omega] at q
          · rintro ⟨s1, s2⟩
            refine ⟨site_tr raw.symm ag.symm he (by omega) e1 e2 c0' e3' s1, fun p hp => ?_⟩
            have p1 := hp.2.2.2 _ c0; have p2 := hp.2.2.1
            have t := adj_tr ag (d1 := p-a) (d2 := e0+k) (by omega) hd (by rwa [show a+(p-a) = p by ring])
            have q := (ih (p-a-e0).toNat (by omega) (Or.inr ⟨e0+k, by omega, hd, hc⟩)).2 (by
              rw [show e0 + ((p-a-e0).toNat:ℤ) = p-a by omega]; exact s2 _ t)
            rwa [show a + (e0 + ((p-a-e0).toNat:ℤ)) = p by omega] at q
        tauto
      · have hc' := fun h => hc ((ag _ (by omega) hd).2 h)
        exact ⟨fun h2 => absurd (h.1 h2) hc, fun h2 => absurd (h1.1 h2) hc'⟩
  intro d hd h2
  have := key (d-e0).toNat (by rw [show e0 + ((d-e0).toNat:ℤ) = d by omega]; exact h2)
  rwa [show e0 + ((d-e0).toNat:ℤ) = d by omega] at this
end agree
/-- a run of `R` steps, always with a pair of largest disjoint count -/
structure Run (w : ℤ → α) (n : ℤ) (R : ℕ) where
  C : ℕ → Finset ℤ
  x : ℕ → List α
  y : ℕ → List α
  n1 : 1 ≤ n
  C0 : C 0 = Icc 0 n
  st : ∀ t < R, Step w (C t) (C (t+1)) (x t) (y t)
  mx : ∀ t < R, ∀ u v (D : Finset ℤ), (∀ b ∈ D, Site w (C t) u v b) → (∀ a ∈ D, ∀ b ∈ D, ¬ Adj (C t) a b) → D.card ≤ (C t \ C (t+1)).card
  pos : ∀ t < R, 1 ≤ (C t \ C (t+1)).card
namespace Run
variable {w : ℤ → α} {n : ℤ} {R : ℕ} (H : Run w n R)
def f (t : ℕ) : ℕ := (H.C t \ H.C (t+1)).card
include H
lemma anti {s t : ℕ} (h : s ≤ t) (ht : t ≤ R) : H.C t ⊆ H.C s := by
  induction t, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ t h ih => exact (Finset.coe_subset.1 (H.st t (by omega)).1).trans (ih (by omega))
lemma sub {t : ℕ} (ht : t ≤ R) {b : ℤ} (h : b ∈ H.C t) : 0 ≤ b ∧ b ≤ n := by
  have := H.anti (Nat.zero_le t) ht h; rw [H.C0, mem_Icc] at this; exact this
lemma ends {t : ℕ} (ht : t ≤ R) : 0 ∈ H.C t ∧ n ∈ H.C t := by
  have hn := H.n1
  induction t with
  | zero => rw [H.C0, mem_Icc, mem_Icc]; omega
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have s := H.st t (by omega)
    constructor
    · by_contra hc
      obtain ⟨⟨a, c, ha, _⟩, _⟩ := (s.2 0 (mem_coe.2 h1)).1 (fun h => hc (mem_coe.1 h))
      have := (H.sub (by omega) (mem_coe.1 ha.1)).1; have := ha.2.2.1; omega
    · by_contra hc
      obtain ⟨⟨a, c, _, ha, _⟩, _⟩ := (s.2 n (mem_coe.2 h2)).1 (fun h => hc (mem_coe.1 h))
      have := (H.sub (by omega) (mem_coe.1 ha.2.1)).2; have := ha.2.2.1; omega
/-- **Replay.** Two copies of a word whose outer cuts survive have the same history. -/
lemma replay {T : ℕ} (hT : T ≤ R) {a a' l : ℤ} (hl : 0 ≤ l) (raw : Same w a a' l) (a1 : a ∈ H.C T) (a2 : a+l ∈ H.C T) (b1 : a' ∈ H.C T) (b2 : a'+l ∈ H.C T) :
    ∀ t ≤ T, Ag (H.C t) (H.C t) a a' l := by
  intro t
  induction t with
  | zero =>
    intro _ d d1 d2
    have := H.sub hT a1; have := H.sub hT a2; have := H.sub hT b1; have := H.sub hT b2
    rw [mem_coe, mem_coe, H.C0, mem_Icc, mem_Icc]; omega
  | succ t ih =>
    intro ht d d1 d2
    have g := ih (by omega)
    have s := H.st t (by omega)
    have m := H.anti ht hT
    have m' := H.anti (show t ≤ T by omega) hT
    by_cases e : d = l
    · subst e; exact ⟨fun _ => m b2, fun _ => m a2⟩
    · refine step_agree s s raw g le_rfl hl ?_ ?_ d d1 (Or.inr ⟨l, by omega, le_rfl, m' a2⟩)
      · rw [add_zero]; exact m' a1
      · rw [add_zero, add_zero]; exact ⟨fun _ => m b1, fun _ => m a1⟩
lemma pred {t : ℕ} (ht : t ≤ R) {b : ℤ} (hb : b ∈ H.C t) (h0 : 0 < b) : ∃ a, Adj (H.C t) a b := by
  have ne : ((H.C t).filter fun a => a < b).Nonempty := ⟨0, mem_filter.2 ⟨(H.ends ht).1, h0⟩⟩
  refine ⟨_, (mem_filter.1 (max'_mem _ ne)).1, hb, (mem_filter.1 (max'_mem _ ne)).2, fun c hc => ?_⟩
  by_cases h : c < b
  · exact Or.inl (le_max' _ _ (mem_filter.2 ⟨hc, h⟩))
  · exact Or.inr (not_lt.1 h)
lemma succ {t : ℕ} (ht : t ≤ R) {b : ℤ} (hb : b ∈ H.C t) (h0 : b < n) : ∃ a, Adj (H.C t) b a := by
  have ne : ((H.C t).filter fun a => b < a).Nonempty := ⟨n, mem_filter.2 ⟨(H.ends ht).2, h0⟩⟩
  refine ⟨_, hb, (mem_filter.1 (min'_mem _ ne)).1, (mem_filter.1 (min'_mem _ ne)).2, fun c hc => ?_⟩
  by_cases h : b < c
  · exact Or.inr (min'_le _ _ (mem_filter.2 ⟨hc, h⟩))
  · exact Or.inl (not_lt.1 h)
/-- a removed cut and its neighbours -/
lemma removed {t : ℕ} (ht : t < R) {b : ℤ} (h : b ∈ H.C t \ H.C (t+1)) : ∃ a c, Adj (H.C t) a b ∧ Adj (H.C t) b c ∧ wd w a b = H.x t ∧ wd w b c = H.y t ∧ a ∈ H.C (t+1) ∧ c ∈ H.C (t+1) := by
  rw [mem_sdiff] at h
  have s := H.st t ht
  obtain ⟨⟨a, c, h1, h2, h3, h4⟩, h5⟩ := (s.2 b h.1).1 (fun q => h.2 q)
  refine ⟨a, c, h1, h2, h3, h4, h5 a h1, ?_⟩
  by_contra hc
  exact h.2 (((s.2 c h2.2.1).1 (fun q => hc q)).2 b h2)
lemma nonadj {t : ℕ} (ht : t < R) : ∀ a ∈ H.C t \ H.C (t+1), ∀ b ∈ H.C t \ H.C (t+1), ¬ Adj (H.C t) a b := by
  intro a ha b hb h
  obtain ⟨a', _, h1, _, _, _, h2, _⟩ := H.removed ht hb
  rw [h1.left h] at h2; exact (mem_sdiff.1 ha).2 h2
/-- half of any set of cuts has no two neighbours -/
lemma half {t : ℕ} (Q : Finset ℤ) (hQ : Q ⊆ H.C t) : ∃ D ⊆ Q, Q.card ≤ 2 * D.card ∧ ∀ a ∈ D, ∀ b ∈ D, ¬ Adj (H.C t) a b := by
  obtain ⟨rk, hrk⟩ : ∃ rk : ℤ → ℕ, rk = fun b => ((H.C t).filter fun c => c < b).card := ⟨_, rfl⟩
  have nx : ∀ a b, Adj (H.C t) a b → rk b = rk a + 1 := by
    intro a b h
    rw [hrk]; simp only
    rw [show (H.C t).filter (fun c => c < b) = insert a ((H.C t).filter fun c => c < a) from ?_, card_insert_of_notMem (by simp)]
    ext c; rw [mem_insert, mem_filter, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; have := h.2.2.2 c h1
      by_cases e : c = a
      · exact Or.inl e
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨h.1, h.2.2.1⟩
      · exact ⟨h1, h2.trans h.2.2.1⟩
  have sp := card_filter_add_card_filter_not (s := Q) (fun b => rk b % 2 = 0)
  by_cases h : (Q.filter fun b => ¬ rk b % 2 = 0).card ≤ (Q.filter fun b => rk b % 2 = 0).card
  · refine ⟨_, filter_subset (fun b => rk b % 2 = 0) Q, by omega, fun a ha b hb hab => ?_⟩
    have h1 := (mem_filter.1 ha).2; have h2 := (mem_filter.1 hb).2; have := nx a b hab; omega
  · refine ⟨_, filter_subset (fun b => ¬ rk b % 2 = 0) Q, by omega, fun a ha b hb hab => ?_⟩
    have h1 := (mem_filter.1 ha).2; have h2 := (mem_filter.1 hb).2; have := nx a b hab; omega
/-- a pair occurs at no more than `2 f` cuts -/
lemma sites {t : ℕ} (ht : t < R) {u v : List α} (Q : Finset ℤ) (hQ : ∀ b ∈ Q, Site w (H.C t) u v b) : Q.card ≤ 2 * H.f t := by
  obtain ⟨D, h1, h2, h3⟩ := H.half (t := t) Q (fun b hb => by obtain ⟨a, c, h, _⟩ := hQ b hb; exact h.2.1)
  have := H.mx t ht u v D (fun b hb => hQ b (h1 hb)) h3
  unfold f; omega
/-- the largest count never increases -/
lemma f_step {t : ℕ} (ht : t+1 < R) : H.f (t+1) ≤ H.f t := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = H.C (t+1) \ H.C (t+2) := ⟨_, rfl⟩
  have e1 : H.f (t+1) = D.card := by rw [hD]; rfl
  have hs := H.anti (Nat.le_succ t) (by omega : t+1 ≤ R)
  have rm : ∀ b ∈ D, ∃ a c, Adj (H.C (t+1)) a b ∧ Adj (H.C (t+1)) b c ∧ wd w a b = H.x (t+1) ∧ wd w b c = H.y (t+1) := by
    intro b hb; rw [hD] at hb; obtain ⟨a, c, h1, h2, h3, h4, _⟩ := H.removed ht hb; exact ⟨a, c, h1, h2, h3, h4⟩
  have hna := H.nonadj ht; rw [← hD] at hna
  -- a token that is new at time `t+1` hides a removed cut
  have hid : ∀ p q, Adj (H.C (t+1)) p q → ¬ Adj (H.C t) p q → ∃ e ∈ H.C t \ H.C (t+1), p < e ∧ e < q := by
    intro p q h1 h2
    by_contra hc; push Not at hc
    refine h2 ⟨hs h1.1, hs h1.2.1, h1.2.2.1, fun c hc' => ?_⟩
    by_contra hn
    have := hc c (mem_sdiff.2 ⟨hc', fun h => hn (h1.2.2.2 c h)⟩) (by omega); omega
  have tr : ∀ p q p' q', Adj (H.C (t+1)) p q → Adj (H.C (t+1)) p' q' → wd w p q = wd w p' q' → ¬ Adj (H.C t) p q → ¬ Adj (H.C t) p' q' := by
    intro p q p' q' h1 h2 h3 h4 h5
    have o1 := h1.2.2.1; have o2 := h2.2.2.1
    obtain ⟨g1, g2⟩ := (wd_eq o1.le o2.le).1 h3
    have ag := H.replay (T := t+1) (by omega) (by omega) g2.symm h2.1 (by rw [show p' + (q-p) = q' by omega]; exact h2.2.1) h1.1 (by rw [show p + (q-p) = q by omega]; exact h1.2.1) t (by omega)
    have := adj_tr ag (d1 := 0) (d2 := q-p) le_rfl le_rfl (by rw [add_zero, show p' + (q-p) = q' by omega]; exact h5)
    rw [add_zero, show p + (q-p) = q by omega] at this; exact h4 this
  rw [e1]
  by_cases h1 : ∃ b ∈ D, ∃ a, Adj (H.C (t+1)) a b ∧ ¬ Adj (H.C t) a b
  · obtain ⟨b0, hb0, a0, h2, h3⟩ := h1
    have : ∀ b ∈ D, ∃ e ∈ H.C t \ H.C (t+1), ∃ a, Adj (H.C (t+1)) a b ∧ a < e ∧ e < b := by
      intro b hb
      obtain ⟨a, c, r1, _, r2, _⟩ := rm b hb
      obtain ⟨a', c', r1', _, r2', _⟩ := rm b0 hb0
      rw [← r1'.left h2] at h3
      obtain ⟨e, he, k⟩ := hid a b r1 (tr _ _ _ _ r1' r1 (r2'.trans r2.symm) h3)
      exact ⟨e, he, a, r1, k⟩
    choose! e he a ha using this
    refine card_le_card_of_injOn e (fun b hb => he b hb) fun b hb b' hb' h => ?_
    have u1 := ha b hb; have u2 := ha b' hb'; have h : e b = e b' := h; rw [h] at u1
    have := u1.1.2.2.2 b' u2.1.2.1; have := u2.1.2.2.2 b u1.1.2.1
    have := u1.1.2.2.2 _ u2.1.1; have := u2.1.2.2.2 _ u1.1.1; omega
  by_cases h2 : ∃ b ∈ D, ∃ a, Adj (H.C (t+1)) b a ∧ ¬ Adj (H.C t) b a
  · obtain ⟨b0, hb0, a0, h2, h3⟩ := h2
    have : ∀ b ∈ D, ∃ e ∈ H.C t \ H.C (t+1), ∃ a, Adj (H.C (t+1)) b a ∧ b < e ∧ e < a := by
      intro b hb
      obtain ⟨a, c, _, r1, _, r2⟩ := rm b hb
      obtain ⟨a', c', _, r1', _, r2'⟩ := rm b0 hb0
      rw [← r1'.right h2] at h3
      obtain ⟨e, he, k⟩ := hid b c r1 (tr _ _ _ _ r1' r1 (r2'.trans r2.symm) h3)
      exact ⟨e, he, c, r1, k⟩
    choose! e he a ha using this
    refine card_le_card_of_injOn e (fun b hb => he b hb) fun b hb b' hb' h => ?_
    have u1 := ha b hb; have u2 := ha b' hb'; have h : e b = e b' := h; rw [h] at u1
    have := u1.1.2.2.2 b' u2.1.1; have := u2.1.2.2.2 b u1.1.1; omega
  · push Not at h1 h2
    refine H.mx t (by omega) (H.x (t+1)) (H.y (t+1)) D (fun b hb => ?_) fun a ha b hb hab => ?_
    · obtain ⟨a, c, r1, r2, r3, r4⟩ := rm b hb
      exact ⟨a, c, h1 b hb a r1, h2 b hb c r2, r3, r4⟩
    · have m : ∀ b ∈ D, b ∈ H.C (t+1) := fun b hb => by rw [hD] at hb; exact (mem_sdiff.1 hb).1
      exact hna a ha b hb (hab.of_sub (coe_subset.2 hs) (m a ha) (m b hb))
lemma f_anti {s t : ℕ} (h : s ≤ t) (ht : t < R) : H.f t ≤ H.f s := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t h ih => exact (H.f_step ht).trans (ih (by omega))
/-- number of cuts between tokens -/
def _root_.RP.Run.E (H : Run w n R) (t : ℕ) : ℕ := (H.C t).card - 2
lemma card_two {t : ℕ} (ht : t ≤ R) : 2 ≤ (H.C t).card := by
  have := card_le_card (show ({0, n} : Finset ℤ) ⊆ H.C t by intro a ha; rw [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl; exacts [(H.ends ht).1, (H.ends ht).2])
  rwa [card_pair (by have := H.n1; omega)] at this
lemma E_step {t : ℕ} (ht : t < R) : H.E (t+1) + H.f t = H.E t := by
  have : (H.C t \ H.C (t+1)).card + (H.C (t+1)).card = (H.C t).card := card_sdiff_add_card_eq_card (H.anti (Nat.le_succ t) (by omega : t+1 ≤ R))
  have := H.card_two (t := t+1) (by omega)
  unfold E f; omega
lemma sum_f {s t : ℕ} (h : s ≤ t) (ht : t ≤ R) : H.E t + ∑ r ∈ Ico s t, H.f r = H.E s := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t h ih => rw [sum_Ico_succ_top h]; have := H.E_step (t := t) (by omega); have := ih (by omega); omega
/-- the drops between `s` and `j` -/
lemma f_mul {s j : ℕ} (h : s ≤ j) (hj : j < R) : (j - s) * H.f j ≤ H.E s := by
  have := H.sum_f h hj.le
  have h2 : (j-s) * H.f j ≤ ∑ r ∈ Ico s j, H.f r := by
    have := card_nsmul_le_sum (Ico s j) (fun r => H.f r) (H.f j) fun r hr => H.f_anti (mem_Ico.1 hr).2.le hj
    rwa [Nat.card_Ico, smul_eq_mul] at this
  omega
/-- each step makes a new word -/
lemma fresh {r r' : ℕ} (h : r < r') (hr : r' < R) {a b c a' b' c' : ℤ} (hb : b ∈ H.C r \ H.C (r+1)) (h1 : Adj (H.C r) a b) (h2 : Adj (H.C r) b c)
    (hb' : b' ∈ H.C r' \ H.C (r'+1)) (h1' : Adj (H.C r') a' b') (h2' : Adj (H.C r') b' c') : wd w a c ≠ wd w a' c' := by
  intro he
  have o1 := h1.2.2.1; have o2 := h2.2.2.1; have o1' := h1'.2.2.1; have o2' := h2'.2.2.1
  obtain ⟨g1, g2⟩ := (wd_eq (by omega) (by omega)).1 he
  obtain ⟨p, q, k1, k2, _, _, k3, k4⟩ := H.removed (by omega) hb
  obtain rfl := k1.left h1; obtain rfl := k2.right h2
  have s := H.anti (show r+1 ≤ r' by omega) hr.le
  have ag := H.replay (T := r+1) (by omega) (by omega) g2 k3 (by rw [show p + (q-p) = q by ring]; exact k4) (s h1'.1) (by rw [show a' + (q-p) = c' by omega]; exact s h2'.2.1) (r+1) le_rfl
  have e := (ag (b'-a') (by omega) (by omega)).2 (by rw [show a' + (b'-a') = b' by ring]; exact s h1'.2.1)
  have e' := H.anti (Nat.le_succ r) (by omega) e
  have := h1.2.2.2 _ e'; have := h2.2.2.2 _ e'
  exact (mem_sdiff.1 hb).2 (by rwa [show p + (b'-a') = b by omega] at e)
end Run
end RP
