import Mathlib

/-! Prefix codes as numbers in a base (section 8). -/

open Finset
set_option linter.all false
open scoped Classical
namespace OrderedCuts
/-! Prefix codes, written as numbers in base `q+2`. -/
section
variable {n q : ℕ}
/-- the number formed by the first `m` digits; digits are `1..q` -/
def pv (g : Fin n → Fin q) : ℕ → ℕ
  | 0 => 0
  | m+1 => pv g m * (q+2) + (if h : m < n then (g ⟨m, h⟩ : ℕ) + 1 else 1)
/-- keep the digits through position `a`, then zeros -/
def lo (g : Fin n → Fin q) (a : ℕ) : ℕ := pv g (a+1) * (q+2)^(n-1-a)
/-- keep the digits through position `a`, then the largest digit -/
def hi (g : Fin n → Fin q) (a : ℕ) : ℕ := (pv g (a+1) + 1) * (q+2)^(n-1-a) - 1
/-- `y` agrees with the code through position `a` -/
def Mt (g : Fin n → Fin q) (y a : ℕ) : Prop := y / (q+2)^(n-1-a) = pv g (a+1)
def enc (g : Fin n → Fin q) (S : Multiset ℕ) : Multiset ℕ := S.map (lo g) + S.map (hi g)
variable {g : Fin n → Fin q}
lemma dig_lt (m : ℕ) : (if h : m < n then (g ⟨m, h⟩ : ℕ) + 1 else 1) < q + 2 := by
  split_ifs with h
  · have := (g ⟨m, h⟩).2; omega
  · omega
lemma pv_lt (m : ℕ) : pv g m < (q+2)^m := by
  induction m with
  | zero => simp [pv]
  | succ m ih =>
    have := dig_lt (g := g) m
    simp only [pv]; rw [pow_succ]; nlinarith
lemma pv_div (m : ℕ) : pv g (m+1) / (q+2) = pv g m := by
  simp only [pv]
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (dig_lt m), add_zero]
lemma P0 (m : ℕ) : 0 < (q+2)^m := by positivity
lemma mt_iff {y a : ℕ} : Mt g y a ↔ lo g a ≤ y ∧ y ≤ hi g a := by
  unfold Mt lo hi
  have := P0 (q := q) (n-1-a)
  rw [Nat.div_eq_iff this]
  have e : (pv g (a+1) + 1) * (q+2)^(n-1-a) = pv g (a+1) * (q+2)^(n-1-a) + (q+2)^(n-1-a) := by ring
  rw [e]
lemma mt_down {y a b : ℕ} (hab : a ≤ b) (hb : b < n) (h : Mt g y b) : Mt g y a := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b hab ih =>
    refine ih (by omega) ?_
    unfold Mt at h ⊢
    rw [show n-1-b = (n-1-(b+1)) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, h, pv_div]
lemma lo_le_hi (a : ℕ) : lo g a ≤ hi g a := by
  unfold lo hi
  have := P0 (q := q) (n-1-a)
  have e : (pv g (a+1) + 1) * (q+2)^(n-1-a) = pv g (a+1) * (q+2)^(n-1-a) + (q+2)^(n-1-a) := by ring
  omega
lemma mt_lo (a : ℕ) : Mt g (lo g a) a := mt_iff.2 ⟨le_rfl, lo_le_hi a⟩
lemma mt_hi (a : ℕ) : Mt g (hi g a) a := mt_iff.2 ⟨lo_le_hi a, le_rfl⟩
lemma lo_mono {a b : ℕ} (hab : a ≤ b) (hb : b < n) : lo g a ≤ lo g b := (mt_iff.1 (mt_down hab hb (mt_lo b))).1
lemma hi_anti {a b : ℕ} (hab : a ≤ b) (hb : b < n) : hi g b ≤ hi g a := (mt_iff.1 (mt_down hab hb (mt_hi b))).2
lemma hi_lt {a : ℕ} (ha : a < n) : hi g a < (q+2)^n := by
  unfold hi
  have := pv_lt (g := g) (a+1)
  have h1 := P0 (q := q) (n-1-a)
  have h2 : (pv g (a+1) + 1) * (q+2)^(n-1-a) ≤ (q+2)^(a+1) * (q+2)^(n-1-a) := Nat.mul_le_mul_right _ this
  rw [← pow_add, show a+1+(n-1-a) = n by omega] at h2
  have h3 : 0 < (pv g (a+1) + 1) * (q+2)^(n-1-a) := by positivity
  omega
lemma enc_lt {S : Multiset ℕ} (hS : ∀ a ∈ S, a < n) : ∀ y ∈ enc g S, y < (q+2)^n := by
  intro y hy
  unfold enc at hy; rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hy
  rcases hy with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact (lo_le_hi a).trans_lt (hi_lt (hS a ha))
  · exact hi_lt (hS a ha)
lemma enc_card (S : Multiset ℕ) : (enc g S).card = 2 * S.card := by unfold enc; rw [Multiset.card_add, Multiset.card_map, Multiset.card_map]; ring
/-- initial segments are given by a threshold -/
lemma init_seg (p : ℕ → Prop) (n : ℕ) (h : ∀ a b, a ≤ b → b < n → p b → p a) : ∃ τ, ∀ a < n, (p a ↔ a < τ) := by
  by_cases hc : ∃ a, a < n ∧ ¬ p a
  · refine ⟨Nat.find hc, fun a ha => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    · by_contra h2
      exact (Nat.find_spec hc).2 (h _ a (not_lt.1 h2) ha h1)
    · by_contra h2; exact Nat.find_min hc h1 ⟨ha, h2⟩
  · push Not at hc
    exact ⟨n, fun a ha => ⟨fun _ => ha, fun _ => hc a ha⟩⟩
/-- two multisets of equal size whose counts in initial segments differ by at most one -/
def Adj (S T : Multiset ℕ) : Prop := S.card = T.card ∧ ∀ τ, S.countP (· < τ) ≤ T.countP (· < τ) + 1 ∧ T.countP (· < τ) ≤ S.countP (· < τ) + 1
lemma countP_enc (S : Multiset ℕ) (τ : ℕ) : (enc g S).countP (· < τ) = S.countP (fun a => lo g a < τ) + S.countP (fun a => hi g a < τ) := by
  unfold enc; rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map, ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
lemma adj_enc {S T : Multiset ℕ} (hS : ∀ a ∈ S, a < n) (hT : ∀ a ∈ T, a < n) (h : Adj S T) : Adj (enc g S) (enc g T) := by
  refine ⟨by rw [enc_card, enc_card, h.1], fun τ => ?_⟩
  rw [countP_enc, countP_enc]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have s0 : S = 0 := Multiset.eq_zero_of_forall_notMem fun a ha => by have := hS a ha; omega
    have t0 : T = 0 := Multiset.eq_zero_of_forall_notMem fun a ha => by have := hT a ha; omega
    subst s0; subst t0; simp
  -- the full code
  by_cases hz : τ ≤ hi g (n-1)
  · -- no high string is below
    have z : ∀ S : Multiset ℕ, (∀ a ∈ S, a < n) → S.countP (fun a => hi g a < τ) = 0 := by
      intro S hS
      rw [Multiset.countP_eq_zero]; intro a ha
      have := hi_anti (g := g) (show a ≤ n-1 by have := hS a ha; omega) (by omega)
      omega
    rw [z S hS, z T hT]
    obtain ⟨σ, hσ⟩ := init_seg (fun a => lo g a < τ) n fun a b hab hb h => (lo_mono hab hb).trans_lt h
    rw [Multiset.countP_congr rfl fun a ha => propext (hσ a (hS a ha)), Multiset.countP_congr rfl fun a ha => propext (hσ a (hT a ha))]
    simpa using h.2 σ
  · have hl : ∀ a < n, lo g a < τ := by
      intro a ha
      have h1 := lo_mono (g := g) (show a ≤ n-1 by omega) (by omega)
      have := lo_le_hi (g := g) (n-1); omega
    have z : ∀ S : Multiset ℕ, (∀ a ∈ S, a < n) → S.countP (fun a => lo g a < τ) = S.card := by
      intro S hS
      rw [Multiset.countP_eq_card]; intro a ha; exact hl a (hS a ha)
    rw [z S hS, z T hT]
    obtain ⟨σ, hσ⟩ := init_seg (fun a => ¬ hi g a < τ) n fun a b hab hb h => by have := hi_anti (g := g) hab hb; omega
    have w : ∀ S : Multiset ℕ, (∀ a ∈ S, a < n) → S.countP (fun a => hi g a < τ) + S.countP (· < σ) = S.card := by
      intro S hS
      rw [← Multiset.countP_congr rfl fun a ha => propext (hσ a (hS a ha))]
      exact (Multiset.card_eq_countP_add_countP _ _).symm
    have w1 := w S hS; have w2 := w T hT; have := h.2 σ; have := h.1
    omega
end
end OrderedCuts
