import CyclicFeedback.Size

/-! The theorem. -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
lemma KK_one : KK 1 = 2^8193 := by
  have e : LL 1 = 2^8 := by unfold LL; norm_num
  unfold KK DD BB; rw [e, ← pow_mul, ← pow_mul, ← pow_succ']; norm_num
lemma ll21 {g : ℕ} (h : 21 ≤ g) : 1 ≤ Real.log (Real.log g) := by
  have h1 : (21:ℝ) ≤ g := by exact_mod_cast h
  have h2 : 3 ≤ Real.log g := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    calc Real.exp 3 = (Real.exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286^3 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
      _ ≤ g := by norm_num; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
/-- **Lower bound for the order.** -/
theorem order_low {V : Type*} [Fintype V] {G : V → V → Prop} {g : ℕ} (h21 : 21 ≤ g) (hg : GirthGe G g) {S : Finset V} (hS : MinFVS G S) (hc : ¬ Acyc G S) :
    (g:ℝ)^2 ≤ 800 * (Fintype.card V * Real.log (Real.log g)) := by
  have gn := girth_le_card hg hc
  have g1 : (21:ℝ) ≤ g := by exact_mod_cast h21
  have gn' : (g:ℝ) ≤ Fintype.card V := by exact_mod_cast gn
  have L := ll21 h21
  have u := girth_upper' (h21.trans gn) hg hS hc
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hn] at u gn' ⊢
  by_cases h : (g:ℝ)^2 ≤ n
  · nlinarith
  · push Not at h
    have lg : 0 < Real.log g := Real.log_pos (by linarith)
    have ln : 0 < Real.log n := Real.log_pos (by linarith)
    have e1 : Real.log n ≤ 2 * Real.log g := by
      have := Real.log_le_log (by linarith) h.le; rw [Real.log_pow] at this; exact_mod_cast this
    have e2 : Real.log (Real.log n) ≤ 2 * Real.log (Real.log g) := by
      have := Real.log_le_log ln e1; rw [Real.log_mul (by norm_num) lg.ne'] at this
      have := Real.log_two_lt_d9; linarith
    have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ n by linarith)
    linarith
/-- **Upper bound for the order.** -/
theorem order_up {g : ℕ} (hg : Wd 1 ≤ g) (h21 : 21 ≤ g) : ∃ n : ℕ, Good g n ∧ (n:ℝ) * Real.log (Real.log g) ≤ 2720 * (g:ℝ)^2 := by
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.findGreatest (fun d => Wd d ≤ g) g := ⟨_, rfl⟩
  have g0 : 1 ≤ g := by omega
  have hd1 : 1 ≤ d := by rw [hd]; exact Nat.le_findGreatest g0 hg
  have hdg : Wd d ≤ g := by rw [hd]; exact Nat.findGreatest_spec (P := fun d => Wd d ≤ g) (m := 1) g0 hg
  have hdg2 : g < Wd (d+1) := by
    by_contra hc
    by_cases h : d+1 ≤ g
    · exact Nat.findGreatest_is_greatest (P := fun d => Wd d ≤ g) (n := g) (k := d+1) (by omega) h (not_lt.1 hc)
    · have := lt_Wd (d+1); omega
  have gr : (21:ℝ) ≤ g := by exact_mod_cast h21
  have Ld : Real.log (Real.log g) ≤ 40 * d := by
    rw [Real.log_le_iff_le_exp (Real.log_pos (by linarith))]
    exact (Real.log_le_log (by linarith) (by exact_mod_cast hdg2.le)).trans (log_Wd hd1)
  obtain ⟨Bn, b1, b2, b3⟩ := example_g hd1 hdg
  have b4 : (Fintype.card (GV d Bn) : ℝ) * d ≤ 68 * (g:ℝ)^2 := by exact_mod_cast b3
  have gg : GirthGe (GA d Bn) g := fun v r hw hr => b2.trans (girth_L hd1 v r hw hr)
  refine ⟨_, ⟨GV d Bn, _, GA d Bn, SC d Bn, rfl, gg, min_L hd1 b1, cyc_L hd1 b1⟩, ?_⟩
  have := mul_le_mul_of_nonneg_left Ld (show (0:ℝ) ≤ Fintype.card (GV d Bn) from Nat.cast_nonneg _)
  linarith
/-- **Theorem.** The least order is `Θ(g² / log log g)`. -/
theorem minOrder_theta {g : ℕ} (hg0 : 2^90123 ≤ g) :
    (g:ℝ)^2 / Real.log (Real.log g) / 800 ≤ minOrder g ∧ (minOrder g : ℝ) ≤ 2720 * ((g:ℝ)^2 / Real.log (Real.log g)) := by
  have h21 : 21 ≤ g := by
    refine le_trans ?_ hg0
    calc 21 ≤ 2^5 := by norm_num
      _ ≤ 2^90123 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hg : Wd 1 ≤ g := by
    refine (Wd_le one_pos).trans (le_trans (le_of_eq ?_) hg0)
    rw [KK_one, ← pow_mul, show 8193 * (11 * 1) = 90123 by norm_num]
  have L := ll21 h21
  have L0 : 0 < Real.log (Real.log g) := by linarith
  obtain ⟨n, h1, h2⟩ := order_up hg h21
  constructor
  · have h3 : Good g (minOrder g) := Nat.sInf_mem (s := {n | Good g n}) ⟨n, h1⟩
    obtain ⟨V, i, G, S, e, a, b, c⟩ := h3
    have := order_low h21 a b c
    rw [e] at this
    rw [div_div, div_le_iff₀ (by positivity)]; linarith
  · have h3 : minOrder g ≤ n := Nat.sInf_le (s := {n | Good g n}) h1
    have h4 : (minOrder g : ℝ) ≤ n := by exact_mod_cast h3
    refine h4.trans ?_
    rw [mul_div_assoc', le_div_iff₀ L0]; exact h2
/-- every shortest closed walk is a cycle, so `GirthGe` is the usual lower bound on the length of a directed cycle -/
theorem girthGe_iff {V : Type*} {G : V → V → Prop} {g : ℕ} :
    GirthGe G g ↔ ∀ (r : ℕ) (p : ℕ → V), 0 < r → (∀ i < r, G (p i) (p (i+1))) → p r = p 0 → Set.InjOn p (Set.Iio r) → g ≤ r := by
  have path : ∀ {p : ℕ → V} (a k : ℕ), (∀ i < a + k, G (p i) (p (i+1))) → Step G (p a) (p (a+k)) k := by
    intro p a k; induction k with
    | zero => intro _; exact Step.nil
    | succ k ih => intro h; exact (ih fun i hi => h i (by omega)).step (h (a+k) (by omega))
  constructor
  · intro h r p hr hp he _
    have := path (p := p) 0 r (fun i hi => hp i (by omega))
    rw [zero_add, he] at this; exact h _ _ this hr
  · intro h v r
    induction r using Nat.strong_induction_on generalizing v with
    | _ r ih =>
      intro hw hr
      have fn : ∀ {w r}, Step G v w r → ∃ p : ℕ → V, p 0 = v ∧ p r = w ∧ ∀ i < r, G (p i) (p (i+1)) := by
        intro w r hw
        induction hw with
        | nil => exact ⟨fun _ => v, rfl, rfl, fun i hi => by omega⟩
        | @step w x r _ hG ih =>
          obtain ⟨p, p1, p2, p3⟩ := ih
          refine ⟨fun i => if i ≤ r then p i else x, by simp [p1], by simp, fun i hi => ?_⟩
          by_cases h : i = r
          · subst h; simp [p2, hG]
          · simp only [if_pos (show i ≤ r by omega), if_pos (show i + 1 ≤ r by omega)]; exact p3 i (by omega)
      obtain ⟨p, p1, p2, p3⟩ := fn hw
      by_cases hi : Set.InjOn p (Set.Iio r)
      · exact h r p hr p3 (p2.trans p1.symm) hi
      · have : ∃ i j, i < j ∧ j < r ∧ p i = p j := by
          unfold Set.InjOn at hi; push Not at hi
          obtain ⟨i, h1, j, h2, h3, h4⟩ := hi
          rcases lt_or_gt_of_ne h4 with h5 | h5
          · exact ⟨i, j, h5, h2, h3⟩
          · exact ⟨j, i, h5, h1, h3.symm⟩
        obtain ⟨i, j, h1, h2, h3⟩ := this
        have := path (p := p) i (j-i) (fun k hk => p3 k (by omega))
        rw [show i + (j-i) = j by omega, ← h3] at this
        exact (ih (j-i) (by omega) _ this (by omega)).trans (by omega)
end CyclicFeedback
