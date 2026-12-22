import Mathlib

/-!
# Lemma 4.1 (the master inequality), stated for an arbitrary incidence relation

`P` are the marked positions with weights `μ`, `ι` are the long words `J`, and `R p j` says that
the word `V(p,d)` is a substring of the word `j`. The masses `x` maximise the weighted log-mass.
-/

open Finset Filter Topology

namespace Attractor

variable {P ι : Type*} [Fintype P] [Fintype ι] [DecidableEq ι]

/-- mass of the long words that contain the word of `p` -/
noncomputable def z (R : P → ι → Prop) [∀ p j, Decidable (R p j)] (x : ι → ℝ) (p : P) : ℝ :=
  ∑ j, if R p j then x j else 0

theorem master_inequality (μ : P → ℝ) (hμ : ∀ p, 0 < μ p) (R : P → ι → Prop)
    [∀ p j, Decidable (R p j)] (hR : ∀ p, ∃ j, R p j) [Nonempty P] :
    ∃ x : ι → ℝ, (∀ j, 0 ≤ x j) ∧ ∑ j, x j = ∑ p, μ p ∧
      (∀ p, 0 < z R x p) ∧
      (∀ j, ∑ p, (if R p j then μ p / z R x p else 0) ≤ 1) ∧
      (∀ p, μ p ≤ z R x p) ∧ (∀ p, z R x p ≤ ∑ p, μ p) := by
  classical
  set G : ℝ := ∑ p, μ p with hG
  have hGpos : 0 < G := Finset.sum_pos (fun p _ => hμ p) univ_nonempty
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have : Nonempty ι := ⟨(hR p₀).choose⟩
  have zcont : ∀ p, Continuous fun x : ι → ℝ => z R x p := by
    intro p
    unfold z
    refine continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact continuous_apply j
    · exact continuous_const
  -- the feasible set
  let K : Set (ι → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = G}
  have Kle : ∀ x ∈ K, ∀ j, x j ≤ G := by
    intro x hx j
    rw [← hx.2]
    exact Finset.single_le_sum (fun i _ => hx.1 i) (mem_univ j)
  have Kclosed : IsClosed K := by
    have h1 : IsClosed {x : ι → ℝ | ∀ j, 0 ≤ x j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {x : ι → ℝ | ∑ j, x j = G} :=
      isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
    exact h1.inter h2
  have Kcompact : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0:ℝ)) (b := G)) Kclosed ?_
    intro x hx j _
    exact ⟨hx.1 j, Kle x hx j⟩
  have znn : ∀ x ∈ K, ∀ p, 0 ≤ z R x p := by
    intro x hx p
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact hx.1 j
    · exact le_rfl
  have zle : ∀ x ∈ K, ∀ p, z R x p ≤ G := by
    intro x hx p
    rw [← hx.2]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact hx.1 j
  -- the uniform mass is feasible and sees every position
  let c : ℝ := G / Fintype.card ι
  have cardpos : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have cpos : 0 < c := div_pos hGpos cardpos
  let x₀ : ι → ℝ := fun _ => c
  have hx₀ : x₀ ∈ K := by
    refine ⟨fun _ => cpos.le, ?_⟩
    simp only [x₀, c, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have zx₀ : ∀ p, 0 < z R x₀ p := by
    intro p
    obtain ⟨j, hj⟩ := hR p
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
    · split_ifs
      · exact cpos.le
      · exact le_rfl
    · simp [hj, x₀, cpos]
  -- maximise the product of powers, which is continuous up to the boundary
  let Ψ : (ι → ℝ) → ℝ := fun x => ∏ p, (z R x p) ^ (μ p)
  have Ψcont : Continuous Ψ :=
    continuous_finsetProd _ fun p _ => (zcont p).rpow_const fun _ => Or.inr (hμ p).le
  obtain ⟨x, hxK, hmax⟩ := Kcompact.exists_isMaxOn ⟨x₀, hx₀⟩ Ψcont.continuousOn
  have Ψpos : 0 < Ψ x :=
    lt_of_lt_of_le (Finset.prod_pos fun p _ => Real.rpow_pos_of_pos (zx₀ p) _) (hmax hx₀)
  have zpos : ∀ p, 0 < z R x p := by
    intro p
    refine lt_of_le_of_ne (znn x hxK p) fun h => ?_
    have : Ψ x = 0 := Finset.prod_eq_zero (mem_univ p) (by
      rw [← h]; exact Real.zero_rpow (hμ p).ne')
    exact Ψpos.ne' this
  have key : ∀ j, ∑ p, (if R p j then μ p / z R x p else 0) ≤ 1 := by
    intro j
    let a : P → ℝ := fun p => (if R p j then G / z R x p else 0) - 1
    have ha : ∀ p, -1 ≤ a p := by
      intro p
      simp only [a]
      split_ifs
      · have := div_pos hGpos (zpos p); linarith
      · simp
    -- moving mass towards `j` does not increase the product
    have step : ∀ t : ℝ, 0 < t → t < 1 → ∑ p, μ p * (a p / (1 + t * a p)) ≤ 0 := by
      intro t t0 t1
      let y : ι → ℝ := fun i => (1 - t) * x i + if i = j then t * G else 0
      have hy : y ∈ K := by
        refine ⟨fun i => ?_, ?_⟩
        · have h1 : 0 ≤ (1 - t) * x i := mul_nonneg (by linarith) (hxK.1 i)
          have h2 : 0 ≤ (if i = j then t * G else 0) := by
            split_ifs
            · exact (mul_pos t0 hGpos).le
            · exact le_rfl
          exact add_nonneg h1 h2
        · simp only [y, sum_add_distrib, ← mul_sum, hxK.2, sum_ite_eq', mem_univ, ite_true]
          ring
      have b_pos : ∀ p, 0 < 1 + t * a p := by
        intro p
        nlinarith [ha p]
      have hz : ∀ p, z R y p = z R x p * (1 + t * a p) := by
        intro p
        have e1 : z R y p = (1 - t) * z R x p + if R p j then t * G else 0 := by
          unfold z
          rw [mul_sum]
          have : (if R p j then t * G else 0) = ∑ i, if i = j then (if R p i then t * G else 0) else 0 := by
            simp
          rw [this, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          by_cases h2 : i = j
          · subst h2
            by_cases h1 : R p i <;> simp [y, h1]
          · by_cases h1 : R p i <;> simp [y, h1, h2]
        rw [e1]
        have hzp := (zpos p).ne'
        by_cases h : R p j
        · simp only [a, h, ite_true]; field_simp; ring
        · simp only [a, h, ite_false]; ring
      have hle : Ψ y ≤ Ψ x := hmax hy
      have hfac : Ψ y = Ψ x * ∏ p, (1 + t * a p) ^ (μ p) := by
        simp only [Ψ]
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun p _ => ?_
        rw [hz p, Real.mul_rpow (zpos p).le (b_pos p).le]
      have hprod : ∏ p, (1 + t * a p) ^ (μ p) ≤ 1 := by
        rw [hfac] at hle
        by_contra hcon
        push_neg at hcon
        nlinarith
      have hlog : ∑ p, μ p * Real.log (1 + t * a p) ≤ 0 := by
        have h1 : Real.log (∏ p, (1 + t * a p) ^ (μ p)) = ∑ p, μ p * Real.log (1 + t * a p) := by
          rw [Real.log_prod (fun p _ => (Real.rpow_pos_of_pos (b_pos p) _).ne')]
          exact sum_congr rfl fun p _ => Real.log_rpow (b_pos p) _
        rw [← h1]
        exact Real.log_nonpos (prod_nonneg fun p _ => (Real.rpow_pos_of_pos (b_pos p) _).le) hprod
      have hbound : ∀ p, t * (a p / (1 + t * a p)) ≤ Real.log (1 + t * a p) := by
        intro p
        have h1 := Real.one_sub_inv_le_log_of_pos (b_pos p)
        have h2 : t * (a p / (1 + t * a p)) = 1 - (1 + t * a p)⁻¹ := by
          have := (b_pos p).ne'
          field_simp
          ring
        linarith
      have h3 : t * ∑ p, μ p * (a p / (1 + t * a p)) ≤ 0 := by
        rw [mul_sum]
        refine le_trans (sum_le_sum fun p _ => ?_) hlog
        have := mul_le_mul_of_nonneg_left (hbound p) (hμ p).le
        linarith
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_pos t0 hcon]
    -- let `t → 0`
    have hlim : Tendsto (fun t : ℝ => ∑ p, μ p * (a p / (1 + t * a p))) (𝓝[>] 0)
        (𝓝 (∑ p, μ p * a p)) := by
      have hc : ContinuousAt (fun t : ℝ => ∑ p, μ p * (a p / (1 + t * a p))) 0 := by
        refine tendsto_finsetSum _ fun p _ => ?_
        have hlin : ∀ q : ℝ, ContinuousAt (fun t : ℝ => 1 + t * q) 0 := fun q => by fun_prop
        have hne : (1:ℝ) + 0 * a p ≠ 0 := by rw [zero_mul, add_zero]; exact one_ne_zero
        exact ContinuousAt.mul continuousAt_const
          (ContinuousAt.div continuousAt_const (hlin (a p)) hne)
      have := hc.tendsto
      simp only [zero_mul, add_zero, div_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hfinal : ∑ p, μ p * a p ≤ 0 := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      exact step t ht.1 ht.2
    have hrew : ∑ p, μ p * a p = G * (∑ p, if R p j then μ p / z R x p else 0) - G := by
      simp only [a, mul_sub, mul_one, sum_sub_distrib, ← hG]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      split_ifs
      · ring
      · simp
    rw [hrew] at hfinal
    by_contra hcon
    push_neg at hcon
    nlinarith
  refine ⟨x, hxK.1, hxK.2, zpos, key, ?_, zle x hxK⟩
  intro p
  obtain ⟨j, hj⟩ := hR p
  have h1 : μ p / z R x p ≤ 1 := by
    refine le_trans ?_ (key j)
    have := Finset.single_le_sum (f := fun q => if R q j then μ q / z R x q else 0)
      (fun q _ => by
        split_ifs
        · exact (div_pos (hμ q) (zpos q)).le
        · exact le_rfl) (mem_univ p)
    simpa [hj] using this
  rwa [div_le_one (zpos p)] at h1

end Attractor
