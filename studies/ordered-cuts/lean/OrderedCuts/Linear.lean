import OrderedCuts.LinearGraph

/-! Directed linear cut, both bounds with logarithms. -/

open Finset
set_option linter.all false
open scoped Classical
namespace OrderedCuts
lemma log_KK (d : ℕ) : Real.log (KK d) = Real.log 2 + 16^(2*d) * (8 * d * Real.log 16) := by
  have h : (KK d : ℝ) = 2 * (((16:ℝ)^(2*d))^4)^(16^(2*d)) := by
    unfold KK DD BB LL; rw [Nat.add_sub_cancel]; push_cast; rfl
  rw [h, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring
/-- the number of terminals is at most doubly exponential in `d` -/
lemma loglog_KK {d : ℕ} (hd : 0 < d) : Real.log (KK (d+1)) ≤ Real.exp (18 * d) := by
  rw [log_KK]
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd
  have l2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have l16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have e256 : (256:ℝ) ≤ Real.exp 6 := by
    have h2 : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    calc (256:ℝ) ≤ 2.7^6 := by norm_num
      _ ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num) h2 6
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  have p1 : (16:ℝ)^(2*(d+1)) ≤ Real.exp (6 * (d+1)) := by
    calc (16:ℝ)^(2*(d+1)) = 256^(d+1) := by rw [pow_mul]; norm_num
      _ ≤ (Real.exp 6)^(d+1) := pow_le_pow_left₀ (by norm_num) e256 _
      _ = Real.exp (6 * (d+1)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have p2 : 8 * ((d+1:ℕ):ℝ) * Real.log 16 ≤ 45 * d := by rw [l16]; push_cast; nlinarith
  have p3 : (45:ℝ) * d + 1 ≤ Real.exp (6 * d) := by
    have h1 : (46:ℝ) * d ≤ 46 * Real.exp (d-1) := by have := Real.add_one_le_exp ((d:ℝ)-1); linarith
    have h2 : (46:ℝ) ≤ Real.exp 6 := by linarith
    have h3 : Real.exp 6 * Real.exp (d-1) ≤ Real.exp (6*d) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h4 : 46 * Real.exp (d-1) ≤ Real.exp 6 * Real.exp (d-1) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    linarith
  have q : (1:ℝ) ≤ Real.exp (6*(d+1)) := Real.one_le_exp (by linarith)
  calc Real.log 2 + 16^(2*(d+1)) * (8 * ((d+1:ℕ):ℝ) * Real.log 16) ≤ Real.exp (6*(d+1)) + Real.exp (6*(d+1)) * (45*d) := by
        refine add_le_add (by linarith) (mul_le_mul p1 p2 ?_ (Real.exp_pos _).le)
        rw [l16]; positivity
    _ = Real.exp (6*(d+1)) * (45*d+1) := by ring
    _ ≤ Real.exp (6*(d+1)) * Real.exp (6*d) := mul_le_mul_of_nonneg_left p3 (Real.exp_pos _).le
    _ ≤ Real.exp (18*d) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
lemma KK_mono {a b : ℕ} (h : a ≤ b) : KK a ≤ KK b := by
  unfold KK DD BB LL
  refine Nat.mul_le_mul_left 2 ?_
  have h16 : 16^(2*a) ≤ 16^(2*b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left h16 4) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
lemma lt_KK (d : ℕ) : d < KK d := by
  unfold KK DD BB LL
  rw [Nat.add_sub_cancel]
  have h1 : 2*d < 16^(2*d) := Nat.lt_pow_self (by norm_num)
  have h2 : 16^(2*d) ≤ (16^(2*d))^4 := Nat.le_self_pow (by norm_num) _
  have h3 : (16^(2*d))^4 ≤ ((16^(2*d))^4)^(16^(2*d)) := Nat.le_self_pow (by positivity) _
  omega
/-- the largest `d` whose instance fits -/
lemma choose_d {k : ℕ} (hk : KK 1 ≤ k) : ∃ d, 1 ≤ d ∧ KK d ≤ k ∧ Real.log (Real.log k) ≤ 18 * d := by
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.findGreatest (fun d => KK d ≤ k) k := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by rw [hd]; exact Nat.le_findGreatest (by have := lt_KK 1; omega) hk
  have hdk : KK d ≤ k := by rw [hd]; exact Nat.findGreatest_spec (P := fun d => KK d ≤ k) (m := 1) (by have := lt_KK 1; omega) hk
  have hdk2 : k < KK (d+1) := by
    by_contra hc
    by_cases h : d+1 ≤ k
    · exact Nat.findGreatest_is_greatest (P := fun d => KK d ≤ k) (n := k) (k := d+1) (by omega) h (not_lt.1 hc)
    · have := lt_KK (d+1); omega
  have hdr : (0:ℝ) < d := by exact_mod_cast hd1
  have k4 : (4:ℝ) ≤ k := by
    have : 4 ≤ KK 1 := by
      unfold KK DD BB LL; rw [Nat.add_sub_cancel]
      have h3 : (16^(2*1))^4 ≤ ((16^(2*1))^4)^(16^(2*1)) := Nat.le_self_pow (by positivity) _
      omega
    exact_mod_cast this.trans hk
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  have ll : Real.log (Real.log k) ≤ 18 * d := by
    rw [Real.log_le_iff_le_exp hlog]
    refine le_trans (Real.log_le_log (by linarith) ?_) (loglog_KK hd1)
    exact_mod_cast hdk2.le
  exact ⟨d, hd1, hdk, ll⟩
/-- **Lower bound.** For every number `k ≥ KK 1` of terminals there is an instance with positive costs and feasible lengths whose
cuts all cost at least `log log k / 36` times the value of the lengths. -/
theorem linear_cut_lower {k : ℕ} (hk : KK 1 ≤ k) : ∃ (d : ℕ) (E : Finset ((Fin d → ℕ) × (Fin d → ℕ))) (u : Fin k → (Fin d → ℕ)) (c l : (Fin d → ℕ) × (Fin d → ℕ) → ℝ),
    Function.Injective u ∧ (∀ e ∈ E, 0 < c e) ∧ Feasible E u l ∧ ∀ D, IsCut E u D → 0 < ∑ e ∈ D, c e ∧ Real.log (Real.log k) / 36 * ∑ e ∈ E, c e * l e ≤ ∑ e ∈ D, c e := by
  obtain ⟨d, hd1, hdk, ll⟩ := choose_d hk
  have hdr : (0:ℝ) < d := by exact_mod_cast hd1
  refine ⟨d, EL d, uL d k, cL d, lL d, ?_, fun e he => cost_pos he, feasible_L hd1 k, fun D hD => ?_⟩
  · intro i j h
    have := congrFun h ⟨0, hd1⟩
    unfold uL at this; exact Fin.ext (by omega)
  · have h1 := cut_L hd1 hdk hD
    refine ⟨by linarith, ?_⟩
    have h2 := lp_L hd1
    have h0 : 0 ≤ ∑ e ∈ EL d, cL d e * lL d e := sum_nonneg fun e he => mul_nonneg (cost_pos he).le ((feasible_L hd1 k).1 e he)
    calc Real.log (Real.log k) / 36 * ∑ e ∈ EL d, cL d e * lL d e ≤ (d/2) * ∑ e ∈ EL d, cL d e * lL d e := mul_le_mul_of_nonneg_right (by linarith) h0
      _ ≤ (d/2) * (1/d) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1/2 := by field_simp
      _ ≤ _ := h1
/-- The upper bound with natural logarithms. -/
theorem linear_cut_upper' {V : Type*} {k : ℕ} (hk : 21 ≤ k) (E : Finset (V × V)) (u : Fin k → V) (c l : V × V → ℝ) (hc : ∀ e ∈ E, 0 ≤ c e) (hF : Feasible E u l) :
    ∃ D, IsCut E u D ∧ ∑ e ∈ D, c e ≤ 64 * Real.log (Real.log k) * ∑ e ∈ E, c e * l e := by
  obtain ⟨D, h1, h2⟩ := linear_cut_upper E u c l hc hF
  refine ⟨D, h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun e he => mul_nonneg (hc e he) (hF.1 e he)))⟩
  have kr : (21:ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (3:ℝ) ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h2 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    calc Real.exp 3 = (Real.exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286^3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 3
      _ ≤ 21 := by norm_num
      _ ≤ k := kr
  have h4 : (Nat.log 2 k : ℝ) * Real.log 2 ≤ Real.log k := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h5 : (Nat.log 2 k : ℝ) + 2 ≤ (Real.log k)^2 := by
    have := Real.log_two_gt_d9
    have h0 : (0:ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _
    nlinarith
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_pow] at h6
  push_cast at h6; linarith
end OrderedCuts
