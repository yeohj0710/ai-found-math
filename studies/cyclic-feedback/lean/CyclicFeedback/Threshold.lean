import Mathlib

/-! One threshold for all arcs, chosen by averaging (section 3 of the paper). -/

open Finset MeasureTheory intervalIntegral
set_option linter.all false
namespace CyclicFeedback
lemma congr_Ioo {f g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (h : ∀ x, p < x → x < q → f x = g x) : ∫ x in p..q, f x = ∫ x in p..q, g x := by
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton q).ae_notMem volume] with x hx hx2
  rw [Set.uIoc_of_le hpq] at hx2
  exact h x hx2.1 (lt_of_le_of_ne hx2.2 hx)
lemma int_exp {lam : ℝ} (hl : 0 < lam) (p q : ℝ) : lam * ∫ a in p..q, Real.exp (-lam*(a-1/8)) = Real.exp (-lam*(p-1/8)) - Real.exp (-lam*(q-1/8)) := by
  have h : ∀ x ∈ Set.uIcc p q, HasDerivAt (fun a => -Real.exp (-lam*(a-1/8))) (lam * Real.exp (-lam*(x-1/8))) x := by
    intro x _
    have h1 : HasDerivAt (fun a : ℝ => -lam*(a-1/8)) (-lam) x := by
      have := ((hasDerivAt_id x).sub_const (1/8)).const_mul (-lam)
      rw [mul_one] at this; exact this
    have := h1.exp.neg
    convert this using 1; ring
  rw [← intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous fun a : ℝ => lam * Real.exp (-lam*(a-1/8))).intervalIntegrable _ _)]
  ring
lemma arc_int {lam d t l p q : ℝ} (hl : 0 < lam) : IntervalIntegrable (fun a => Real.exp (-lam*(a-1/8)) * ((if t ≤ a ∧ a < t + l then (1:ℝ) else 0) - lam*l*((if t ≤ a then (1:ℝ) else 0) + 1/d))) volume p q := by
  have m1 : Measurable fun a : ℝ => (if t ≤ a ∧ a < t + l then (1:ℝ) else 0) := Measurable.ite measurableSet_Ico measurable_const measurable_const
  have m2 : Measurable fun a : ℝ => (if t ≤ a then (1:ℝ) else 0) := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have m3 : Measurable fun a => ((if t ≤ a ∧ a < t + l then (1:ℝ) else 0) - lam*l*((if t ≤ a then (1:ℝ) else 0) + 1/d)) := m1.sub ((m2.add_const _).const_mul _)
  have c : Continuous fun a : ℝ => Real.exp (-lam*(a-1/8)) * (1 + |lam*l| * (1 + |1/d|)) := by fun_prop
  refine (c.intervalIntegrable p q).mono_fun ((by fun_prop : Continuous fun a : ℝ => Real.exp (-lam*(a-1/8))).measurable.mul m3).aestronglyMeasurable (ae_of_all _ fun a => ?_)
  show |Real.exp (-lam*(a-1/8)) * _| ≤ |Real.exp (-lam*(a-1/8)) * _|
  rw [abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 + |lam*l| * (1 + |1/d|))]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) (abs_nonneg _)
    split_ifs <;> simp
/-- contribution of one arc, threshold density `exp (-lam*(a-1/8))` -/
lemma arc_integral {lam d t l : ℝ} (hl : 0 < lam) (hd : 0 < d) (hexp : Real.exp (-lam/8) = 1/(d+1)) (hl0 : 0 ≤ l) :
    ∫ a in (1/8:ℝ)..(1/4), Real.exp (-lam*(a-1/8)) * ((if t ≤ a ∧ a < t + l then (1:ℝ) else 0) - lam*l*((if t ≤ a then (1:ℝ) else 0) + 1/d)) ≤ 0 := by
  obtain ⟨p, hp⟩ : ∃ p, p = max (min t (1/4)) (1/8) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = min (p + l) (1/4) := ⟨_, rfl⟩
  have p1 : 1/8 ≤ p := by rw [hp]; exact le_max_right _ _
  have p2 : p ≤ 1/4 := by rw [hp]; exact max_le (min_le_right _ _) (by norm_num)
  have q1 : p ≤ q := by rw [hq]; exact le_min (by linarith) p2
  have q2 : q ≤ 1/4 := by rw [hq]; exact min_le_right _ _
  have q3 : q ≤ p + l := by rw [hq]; exact min_le_left _ _
  have s1 : ∀ a, 1/8 < a → a < p → a < t := by
    intro a h1 h2; rw [hp, lt_max_iff] at h2
    rcases h2 with h2 | h2
    · exact h2.trans_le (min_le_left _ _)
    · linarith
  have s2 : ∀ a, p < a → a < 1/4 → t ≤ a := by
    intro a h1 h2
    have : min t (1/4) < a := lt_of_le_of_lt (by rw [hp]; exact le_max_left _ _) h1
    rcases min_lt_iff.1 this with h | h <;> linarith
  have s3 : ∀ a, q < a → a < 1/4 → t + l ≤ a := by
    intro a h1 h2
    have h3 : p + l < a := by
      rw [hq] at h1; rcases min_lt_iff.1 h1 with h | h <;> linarith
    have : t ≤ p ∨ p = 1/4 := by
      rw [hp]; rcases le_total t (1/4) with h | h
      · left; rw [min_eq_left h]; exact le_max_left _ _
      · right; rw [min_eq_right h]; norm_num
    rcases this with h | h <;> linarith
  have hf : Continuous fun a : ℝ => Real.exp (-lam*(a-1/8)) := by fun_prop
  rw [← integral_add_adjacent_intervals (arc_int hl (p := 1/8) (q := p)) (arc_int hl), ← integral_add_adjacent_intervals (arc_int hl (p := p) (q := q)) (arc_int hl)]
  have i1 : ∫ a in (1/8:ℝ)..p, Real.exp (-lam*(a-1/8)) * ((if t ≤ a ∧ a < t + l then (1:ℝ) else 0) - lam*l*((if t ≤ a then (1:ℝ) else 0) + 1/d)) = ∫ a in (1/8:ℝ)..p, Real.exp (-lam*(a-1/8)) * (-(lam*l/d)) :=
    congr_Ioo p1 fun a h1 h2 => by have := s1 a h1 h2; rw [if_neg (fun h => absurd h.1 (not_le.2 this)), if_neg (not_le.2 this)]; ring
  have i2 : ∫ a in p..q, Real.exp (-lam*(a-1/8)) * ((if t ≤ a ∧ a < t + l then (1:ℝ) else 0) - lam*l*((if t ≤ a then (1:ℝ) else 0) + 1/d)) ≤ ∫ a in p..q, Real.exp (-lam*(a-1/8)) * (1 - lam*l*(1+1/d)) := by
    refine integral_mono_on_of_le_Ioo q1 (arc_int hl) ((hf.mul continuous_const).intervalIntegrable _ _) fun a ha => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [if_pos (s2 a ha.1 (ha.2.trans_le q2))]
    split_ifs <;> linarith
  have i3 : ∫ a in q..(1/4:ℝ), Real.exp (-lam*(a-1/8)) * ((if t ≤ a ∧ a < t + l then (1:ℝ) else 0) - lam*l*((if t ≤ a then (1:ℝ) else 0) + 1/d)) = ∫ a in q..(1/4:ℝ), Real.exp (-lam*(a-1/8)) * (-(lam*l*(1+1/d))) :=
    congr_Ioo q2 fun a h1 h2 => by
      have := s3 a h1 h2; rw [if_neg (fun h => absurd h.2 (not_lt.2 this)), if_pos (s2 a (lt_of_le_of_lt q1 h1) h2)]; ring
  rw [i1, i3]
  refine (add_le_add le_rfl (add_le_add i2 le_rfl)).trans ?_
  simp only [intervalIntegral.integral_mul_const]
  have e1 := int_exp hl (1/8) p
  have e2 := int_exp hl p q
  have e3 := int_exp hl q (1/4)
  have x1 : Real.exp (-lam*(1/8-1/8)) = 1 := by norm_num
  have x2 : Real.exp (-lam*(1/4-1/8)) = 1/(d+1) := by rw [← hexp]; congr 1; ring
  rw [x1] at e1; rw [x2] at e3
  have b2 : ∫ a in p..q, Real.exp (-lam*(a-1/8)) ≤ Real.exp (-lam*(p-1/8)) * l := by
    have : ∫ a in p..q, Real.exp (-lam*(a-1/8)) ≤ ∫ a in p..q, Real.exp (-lam*(p-1/8)) := by
      refine integral_mono_on q1 (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun a ha => ?_
      refine Real.exp_le_exp.2 ?_
      have := ha.1; nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    refine this.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  generalize (∫ a in (1/8:ℝ)..p, Real.exp (-lam*(a-1/8))) = I1 at *
  generalize (∫ a in p..q, Real.exp (-lam*(a-1/8))) = I2 at *
  generalize (∫ a in q..(1/4:ℝ), Real.exp (-lam*(a-1/8))) = I3 at *
  generalize Real.exp (-lam*(p-1/8)) = K at *
  generalize Real.exp (-lam*(q-1/8)) = K2 at *
  have key : I1 * -(lam*l/d) + (I2 * (1 - lam*l*(1+1/d)) + I3 * -(lam*l*(1+1/d))) = I2 - l * ((lam*I2 + lam*I3) + (lam*I1 + lam*I2 + lam*I3)/d) := by ring
  rw [key, e1, e2, e3]
  have : (K - K2 + (K2 - 1/(d+1))) + (1 - K + (K - K2) + (K2 - 1/(d+1)))/d = K := by field_simp; ring
  rw [this]; linarith
/-- **Choice of a threshold.** -/
theorem threshold {ι : Type*} (E : Finset ι) (c l t : ι → ℝ) {d : ℝ} (hd : 0 < d) (hc : ∀ e ∈ E, 0 ≤ c e) (hl : ∀ e ∈ E, 0 ≤ l e) :
    ∃ a : ℝ, 1/8 ≤ a ∧ a ≤ 1/4 ∧ ∑ e ∈ E, c e * (if t e ≤ a ∧ a < t e + l e then 1 else 0) ≤
      8 * Real.log (d+1) * ∑ e ∈ E, c e * l e * ((if t e ≤ a then 1 else 0) + 1/d) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 8 * Real.log (d+1) := ⟨_, rfl⟩
  have h0 : 0 < lam := by rw [hlam]; exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hexp : Real.exp (-lam/8) = 1/(d+1) := by
    rw [show -lam/8 = -Real.log (d+1) by rw [hlam]; ring, Real.exp_neg, Real.exp_log (by linarith), one_div]
  have hI : IntervalIntegrable (fun a => ∑ e ∈ E, c e * (Real.exp (-lam*(a-1/8)) * ((if t e ≤ a ∧ a < t e + l e then (1:ℝ) else 0) - lam*l e*((if t e ≤ a then (1:ℝ) else 0) + 1/d)))) volume (1/8) (1/4) := by
    have := IntervalIntegrable.sum E (f := fun e a => c e * (Real.exp (-lam*(a-1/8)) * ((if t e ≤ a ∧ a < t e + l e then (1:ℝ) else 0) - lam*l e*((if t e ≤ a then (1:ℝ) else 0) + 1/d)))) (fun e _ => (arc_int h0 (p := 1/8) (q := 1/4)).const_mul (c e))
    convert this using 1
    ext a; simp only [Finset.sum_apply]
  have pos : 0 < ∫ a in (1/8:ℝ)..(1/4), ∑ e ∈ E, c e * (Real.exp (-lam*(a-1/8)) * ((if t e ≤ a ∧ a < t e + l e then (1:ℝ) else 0) - lam*l e*((if t e ≤ a then (1:ℝ) else 0) + 1/d))) := by
    refine intervalIntegral_pos_of_pos_on hI (fun a ha => ?_) (by norm_num)
    have := hcon a ha.1.le ha.2.le
    rw [← hlam, mul_sum] at this
    have e1 : ∑ e ∈ E, c e * (Real.exp (-lam*(a-1/8)) * ((if t e ≤ a ∧ a < t e + l e then (1:ℝ) else 0) - lam*l e*((if t e ≤ a then (1:ℝ) else 0) + 1/d))) =
        Real.exp (-lam*(a-1/8)) * (∑ e ∈ E, c e * (if t e ≤ a ∧ a < t e + l e then 1 else 0) - ∑ e ∈ E, lam * (c e * l e * ((if t e ≤ a then 1 else 0) + 1/d))) := by
      rw [← sum_sub_distrib, mul_sum]; refine sum_congr rfl fun e _ => by ring
    rw [e1]; exact mul_pos (Real.exp_pos _) (by linarith)
  rw [intervalIntegral.integral_finsetSum fun e _ => (arc_int h0).const_mul _] at pos
  refine absurd pos (not_lt.2 (sum_nonpos fun e he => ?_))
  rw [intervalIntegral.integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hc e he) (arc_integral h0 hd hexp (hl e he))
end CyclicFeedback
