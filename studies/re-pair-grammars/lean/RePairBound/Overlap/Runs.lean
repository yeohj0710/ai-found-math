import RePairBound.AllPowers

/-! Runs in which overlapping occurrences count too, the largest count, and missed cuts. The scan and the grammars are those of the other modules. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP.Ov
/-- a run of `R` steps. In every step the chosen pair has the largest count, and overlapping occurrences count too. The replacement is one scan from the left. -/
structure Run {α : Type*} (w : ℤ → α) (n : ℤ) (R : ℕ) where
  C : ℕ → Finset ℤ
  x : ℕ → List α
  y : ℕ → List α
  n1 : 1 ≤ n
  C0 : C 0 = Icc 0 n
  st : ∀ t < R, Step w (C t) (C (t+1)) (x t) (y t)
  mx : ∀ t < R, ∀ u v (Q : Finset ℤ), (∀ b ∈ Q, Site w (C t) u v b) → ∃ D : Finset ℤ, (∀ b ∈ D, Site w (C t) (x t) (y t) b) ∧ Q.card ≤ D.card
  pos : ∀ t < R, 1 ≤ (C t \ C (t+1)).card
namespace Run
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R : ℕ} (H : Run w n R)
/-- the number of replacements in step `t` -/
def f (t : ℕ) : ℕ := (H.C t \ H.C (t+1)).card
/-- the occurrences of the chosen pair -/
noncomputable def P (t : ℕ) : Finset ℤ := (H.C t).filter fun b => Site w (H.C t) (H.x t) (H.y t) b
/-- the largest count at time `t` -/
noncomputable def q (t : ℕ) : ℕ := (H.P t).card
include H
lemma mem_P {t : ℕ} {b : ℤ} : b ∈ H.P t ↔ Site w (H.C t) (H.x t) (H.y t) b := by
  unfold P; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨a, c, h1, _⟩ := h; exact mem_coe.1 h1.2.1, h⟩⟩
lemma q_max {t : ℕ} (ht : t < R) {u v : List α} (Q : Finset ℤ) (hQ : ∀ b ∈ Q, Site w (H.C t) u v b) : Q.card ≤ H.q t := by
  obtain ⟨D, h1, h2⟩ := H.mx t ht u v Q hQ
  exact h2.trans (card_le_card fun b hb => H.mem_P.2 (h1 b hb))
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
lemma f_le_q {t : ℕ} (ht : t < R) : H.f t ≤ H.q t := card_le_card fun b hb => by
  obtain ⟨a, c, h1, h2, h3, h4, _⟩ := H.removed ht hb; exact H.mem_P.2 ⟨a, c, h1, h2, h3, h4⟩
/-- a scan removes at least half of the counted cuts -/
lemma q_le {t : ℕ} (ht : t < R) : H.q t ≤ 2 * H.f t := by
  have ex : ∀ b ∈ (H.P t).filter (fun b => b ∈ H.C (t+1)), ∃ a ∈ H.C t \ H.C (t+1), Adj (H.C t) a b := by
    intro b hb; obtain ⟨h1, h2⟩ := mem_filter.1 hb
    have hs := H.mem_P.1 h1
    by_contra hn; push Not at hn
    obtain ⟨a0, c0, k1, k2, _⟩ := id hs
    refine ((H.st t ht).2 b k1.2.1).2 ⟨hs, fun a ha => ?_⟩ (mem_coe.2 h2)
    by_contra hh; exact hn a (mem_sdiff.2 ⟨mem_coe.1 ha.1, fun h => hh (mem_coe.2 h)⟩) ha
  choose! e e1 e2 using ex
  have c1 : ((H.P t).filter (fun b => b ∈ H.C (t+1))).card ≤ H.f t := card_le_card_of_injOn e (fun b hb => e1 b hb) fun b hb b' hb' h => by
    have a1 := e2 b hb; have a2 := e2 b' hb'; have h : e b = e b' := h; rw [h] at a1; exact a1.right a2
  have c2 : ((H.P t).filter (fun b => b ∉ H.C (t+1))).card ≤ H.f t := card_le_card fun b hb => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hb; exact mem_sdiff.2 ⟨(mem_filter.1 h1).1, h2⟩
  have := card_filter_add_card_filter_not (s := H.P t) (fun b => b ∈ H.C (t+1))
  unfold q; omega
lemma sites {t : ℕ} (ht : t < R) {u v : List α} (Q : Finset ℤ) (hQ : ∀ b ∈ Q, Site w (H.C t) u v b) : Q.card ≤ 2 * H.f t := (H.q_max ht Q hQ).trans (H.q_le ht)
/-- cuts with one pair of tokens have one pair of tokens at every earlier time -/
lemma site_type {s r : ℕ} (hsr : s ≤ r) (hr : r ≤ R) {m m' : ℤ} {u v : List α} (hm : Site w (H.C r) u v m) (hm' : Site w (H.C r) u v m') {x y : List α} (h : Site w (H.C s) x y m) : Site w (H.C s) x y m' := by
  obtain ⟨g, g', j1, j2, j3, j4⟩ := hm'
  obtain ⟨g0, g0', i1, i2, i3, i4⟩ := hm
  have o1 := j1.2.2.1; have o2 := j2.2.2.1; have o3 := i1.2.2.1; have o4 := i2.2.2.1
  obtain ⟨v1, v2⟩ := (wd_eq o3.le o1.le).1 (i3.trans j3.symm)
  obtain ⟨v3, v4⟩ := (wd_eq o4.le o2.le).1 (i4.trans j4.symm)
  have raw : Same w g0 g (g0'-g0) := by
    intro i h1 h2
    by_cases h : i < m - g0
    · exact v2 i h1 h
    · have := v4 (i-(m-g0)) (by omega) (by omega); convert this using 2 <;> omega
  have s1 := H.anti hsr hr
  have ag := H.replay (T := r) hr (by omega) raw (mem_coe.1 i1.1) (by rw [show g0+(g0'-g0) = g0' by ring]; exact mem_coe.1 i2.2.1) (mem_coe.1 j1.1) (by rw [show g+(g0'-g0) = g' by omega]; exact mem_coe.1 j2.2.1) s hsr
  have := site_tr raw ag (d0 := 0) (d := m-g0) (e := g0'-g0) le_rfl (by omega) (by omega) le_rfl (by rw [add_zero]; exact s1 (mem_coe.1 i1.1)) (by rw [show g0+(g0'-g0) = g0' by ring]; exact s1 (mem_coe.1 i2.2.1))
    (by rw [show g0+(m-g0) = m by ring]; exact h)
  rwa [show g+(m-g0) = m' by omega] at this
/-- a cut with a pair at time `r` has a pair at every earlier time -/
lemma site_ex {s r : ℕ} (hsr : s ≤ r) (hr : r ≤ R) {m : ℤ} {u v : List α} (hm : Site w (H.C r) u v m) : ∃ x y, Site w (H.C s) x y m := by
  obtain ⟨a, c, h1, h2, _⟩ := hm
  have := (H.sub hr (mem_coe.1 h1.1)).1; have := h1.2.2.1; have := (H.sub hr (mem_coe.1 h2.2.1)).2; have := h2.2.2.1
  have ms := H.anti hsr hr (mem_coe.1 h1.2.1)
  obtain ⟨p, hp⟩ := H.pred (by omega) ms (by omega); obtain ⟨q, hq⟩ := H.succ (by omega) ms (by omega)
  exact ⟨_, _, p, q, hp, hq, rfl, rfl⟩
end Run
section
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R : ℕ} (H : Run w n R)
/-- **Missed cuts**: at time `s` they had the pair of tokens of the cuts counted in step `t`, at time `t` they do not have the pair of step `t` -/
noncomputable def Mi (s t : ℕ) : Finset ℤ := (H.C t).filter fun z => ¬ Site w (H.C t) (H.x t) (H.y t) z ∧ ∃ m x y, Site w (H.C t) (H.x t) (H.y t) m ∧ Site w (H.C s) x y m ∧ Site w (H.C s) x y z
variable {H}
theorem mi_card {s t : ℕ} (hst : s ≤ t) (ht : t < R) : (Mi H s t).card + H.q t ≤ H.q s := by
  obtain ⟨m, hm⟩ := card_pos.1 ((H.pos t ht).trans (H.f_le_q ht))
  have hm := H.mem_P.1 hm
  obtain ⟨x, y, hS⟩ := H.site_ex hst ht.le hm
  have dj : Disjoint (Mi H s t) (H.P t) := by
    rw [disjoint_left]; intro z h1 h2; exact (mem_filter.1 h1).2.1 (H.mem_P.1 h2)
  unfold Run.q; rw [← card_union_of_disjoint dj]
  refine H.q_max (u := x) (v := y) (by omega) _ fun z hz => ?_
  rcases mem_union.1 hz with hz | hz
  · obtain ⟨_, _, m', x', y', h1, h2, h3⟩ := mem_filter.1 hz
    obtain ⟨rfl, rfl⟩ := h2.uniq (H.site_type hst ht.le hm h1 hS); exact h3
  · exact H.site_type hst ht.le hm (H.mem_P.1 hz) hS
lemma q_anti {s t : ℕ} (hst : s ≤ t) (ht : t < R) : H.q t ≤ H.q s := by have := mi_card (H := H) hst ht; omega
end
namespace Run
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R : ℕ} (H : Run w n R)
include H
/-- number of cuts between tokens -/
def E (H : Run w n R) (t : ℕ) : ℕ := (H.C t).card - 2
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
/-- the drops before `j` -/
lemma q_mul {j : ℕ} (hj : j < R) : j * H.f j ≤ 4 * H.E (j/2) := by
  have h1 := H.sum_f (Nat.div_le_self j 2) hj.le
  have h2 : (j - j/2) * H.q j ≤ ∑ r ∈ Ico (j/2) j, 2 * H.f r := by
    have := card_nsmul_le_sum (Ico (j/2) j) (fun r => 2 * H.f r) (H.q j) fun r hr => (q_anti (mem_Ico.1 hr).2.le hj).trans (H.q_le (by have := (mem_Ico.1 hr).2; omega))
    rwa [Nat.card_Ico, smul_eq_mul] at this
  rw [← mul_sum] at h2
  have h3 : j * H.f j ≤ (2 * (j - j/2)) * H.q j := Nat.mul_le_mul (by omega) (H.f_le_q hj)
  have h4 : (2 * (j - j/2)) * H.q j = 2 * ((j - j/2) * H.q j) := by ring
  omega
end Run
end RP.Ov
