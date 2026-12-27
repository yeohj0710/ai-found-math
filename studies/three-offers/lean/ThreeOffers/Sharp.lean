import ThreeOffers.Offers

/-! No stopping rule does better than 4/5 in general. -/

open MeasureTheory ProbabilityTheory
set_option linter.all false
namespace ThreeOffers
section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Fubini for independent variables, any value spaces -/
lemma freeze' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {U : Ω → α} {W : Ω → β} (hU : Measurable U) (hW : Measurable W) (hi : IndepFun U W P)
    {f : α × β → ℝ} (hf : Measurable f) (hint : Integrable (fun ω => f (U ω, W ω)) P) :
    Integrable (fun ω => ∫ ω', f (U ω, W ω') ∂P) P ∧ ∫ ω, f (U ω, W ω) ∂P = ∫ ω, ∫ ω', f (U ω, W ω') ∂P ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable).1 hi
  haveI : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (P.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have h2 : Integrable f ((P.map U).prod (P.map W)) := by
    rw [← hmap]; exact (integrable_map_measure hf.aestronglyMeasurable (hU.prodMk hW).aemeasurable).2 hint
  have h3 : ∫ ω, f (U ω, W ω) ∂P = ∫ z, f z ∂(P.map fun ω => (U ω, W ω)) :=
    (integral_map (hU.prodMk hW).aemeasurable hf.aestronglyMeasurable).symm
  have h4 : ∀ ω, ∫ y, f (U ω, y) ∂(P.map W) = ∫ ω', f (U ω, W ω') ∂P := fun ω =>
    integral_map hW.aemeasurable (hf.comp measurable_prodMk_left).aestronglyMeasurable
  have h5 := (integrable_map_measure h2.integral_prod_left.aestronglyMeasurable hU.aemeasurable).1 h2.integral_prod_left
  refine ⟨h5.congr (Filter.Eventually.of_forall h4), ?_⟩
  rw [h3, hmap, integral_prod _ h2, integral_map hU.aemeasurable h2.integral_prod_left.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall h4)

/-- any stopping rule for the order `i, j, k`: accept the first offer if it lies in `S₁`, the second if the two seen values lie in `S₂`,
the third if the three values lie in `S₃`, and get nothing otherwise -/
noncomputable def rule (X : Fin 3 → Ω → ℝ) (i j k : Fin 3) (S₁ : Set ℝ) (S₂ : Set (ℝ × ℝ)) (S₃ : Set (ℝ × ℝ × ℝ)) (ω : Ω) : ℝ :=
  open Classical in
  if X i ω ∈ S₁ then X i ω else if (X i ω, X j ω) ∈ S₂ then X j ω else if (X i ω, X j ω, X k ω) ∈ S₃ then X k ω else 0

/-- accept `U` on a set that may depend on an earlier value: never better than `T_U (E W)` -/
lemma accept_le {U W : Ω → ℝ} (hU : Measurable U) (hW : Measurable W) (iU : Integrable U P) (iW : Integrable W P) (hi : IndepFun U W P)
    {S : Set ℝ} (hS : MeasurableSet S) :
    open Classical in ∫ ω, (if U ω ∈ S then U ω else W ω) ∂P ≤ TT P U (∫ ω, W ω ∂P) := by
  classical
  have hf : Measurable (fun z : ℝ × ℝ => if z.1 ∈ S then z.1 else z.2) :=
    Measurable.ite (measurable_fst hS) measurable_fst measurable_snd
  have hint : Integrable (fun ω => if U ω ∈ S then U ω else W ω) P := by
    refine (iU.abs.add iW.abs).mono' (hf.comp (hU.prodMk hW)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    show ‖(if U ω ∈ S then U ω else W ω)‖ ≤ |U ω| + |W ω|
    rw [Real.norm_eq_abs]
    have := abs_nonneg (U ω); have := abs_nonneg (W ω)
    split_ifs <;> linarith
  obtain ⟨i1, e⟩ := freeze' hU hW hi hf hint
  have e' : ∫ ω, (if U ω ∈ S then U ω else W ω) ∂P = ∫ ω, ∫ ω', (if U ω ∈ S then U ω else W ω') ∂P ∂P := e
  rw [e']
  refine integral_mono i1 (int_maxc iU _) fun ω => ?_
  show ∫ ω', (if U ω ∈ S then U ω else W ω') ∂P ≤ max (U ω) (∫ ω, W ω ∂P)
  by_cases h : U ω ∈ S
  · simp [h]
  · simp only [h, if_false]; exact le_max_right _ _

/-- no stopping rule beats the backward induction value -/
theorem rule_le {X : Fin 3 → Ω → ℝ} (h : Offers P X) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {S₁ : Set ℝ} {S₂ : Set (ℝ × ℝ)} {S₃ : Set (ℝ × ℝ × ℝ)} (h1 : MeasurableSet S₁) (h2 : MeasurableSet S₂) (h3 : MeasurableSet S₃) :
    ∫ ω, rule X i j k S₁ S₂ S₃ ω ∂P ≤ TT P (X i) (TT P (X j) (∫ ω, X k ω ∂P)) := by
  classical
  -- replace the last step by taking the third offer
  have hf : Measurable (fun z : ℝ × ℝ × ℝ => if z.1 ∈ S₁ then z.1 else if (z.1, z.2.1) ∈ S₂ then z.2.1 else z.2.2) :=
    Measurable.ite (measurable_fst h1) measurable_fst (Measurable.ite ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) h2)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  have hm : Measurable (fun ω => (X j ω, X k ω)) := (h.meas j).prodMk (h.meas k)
  have hint : Integrable (fun ω => if X i ω ∈ S₁ then X i ω else if (X i ω, X j ω) ∈ S₂ then X j ω else X k ω) P := by
    refine (((h.int i).abs.add (h.int j).abs).add (h.int k).abs).mono' (hf.comp ((h.meas i).prodMk hm)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    show ‖(if X i ω ∈ S₁ then X i ω else if (X i ω, X j ω) ∈ S₂ then X j ω else X k ω)‖ ≤ |X i ω| + |X j ω| + |X k ω|
    rw [Real.norm_eq_abs]
    have := abs_nonneg (X i ω); have := abs_nonneg (X j ω); have := abs_nonneg (X k ω)
    split_ifs <;> linarith
  have le1 : ∫ ω, rule X i j k S₁ S₂ S₃ ω ∂P ≤ ∫ ω, (if X i ω ∈ S₁ then X i ω else if (X i ω, X j ω) ∈ S₂ then X j ω else X k ω) ∂P := by
    refine integral_mono_of_nonneg ?_ hint ?_
    · filter_upwards [h.nonneg i, h.nonneg j, h.nonneg k] with ω a b c
      show 0 ≤ rule X i j k S₁ S₂ S₃ ω
      unfold rule; split_ifs <;> first | assumption | exact le_rfl
    · filter_upwards [h.nonneg i, h.nonneg j, h.nonneg k] with ω a b c
      show rule X i j k S₁ S₂ S₃ ω ≤ _
      unfold rule; split_ifs <;> first | exact le_rfl | assumption
  refine le1.trans ?_
  have hi : IndepFun (X i) (fun ω => (X j ω, X k ω)) P := (h.indep.indepFun_prodMk h.meas j k i hij.symm hik.symm).symm
  obtain ⟨i1, e⟩ := freeze' (h.meas i) hm hi hf hint
  have e' : ∫ ω, (if X i ω ∈ S₁ then X i ω else if (X i ω, X j ω) ∈ S₂ then X j ω else X k ω) ∂P
      = ∫ ω, ∫ ω', (if X i ω ∈ S₁ then X i ω else if (X i ω, X j ω') ∈ S₂ then X j ω' else X k ω') ∂P ∂P := e
  rw [e']
  refine integral_mono i1 (int_maxc (h.int i) _) fun ω => ?_
  show ∫ ω', (if X i ω ∈ S₁ then X i ω else if (X i ω, X j ω') ∈ S₂ then X j ω' else X k ω') ∂P ≤ max (X i ω) (TT P (X j) (∫ ω, X k ω ∂P))
  by_cases hc : X i ω ∈ S₁
  · simp [hc]
  · simp only [hc, if_false]
    refine le_trans ?_ (le_max_right _ _)
    exact accept_le (S := {y | (X i ω, y) ∈ S₂}) (h.meas j) (h.meas k) (h.int j) (h.int k) (h.indep.indepFun hjk) (measurable_prodMk_left h2)
end

/-! the example -/
open scoped ENNReal
/-- the law with mass `1-e` at `a` and `e` at `b` -/
noncomputable def two (e a b : ℝ) : Measure ℝ := ENNReal.ofReal (1-e) • Measure.dirac a + ENNReal.ofReal e • Measure.dirac b
lemma two_prob {e a b : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : IsProbabilityMeasure (two e a b) := by
  constructor
  simp only [two, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]; simp
lemma two_int {e a b : ℝ} (f : ℝ → ℝ) : Integrable f (two e a b) := by
  unfold two
  exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
lemma two_integral {e a b : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (f : ℝ → ℝ) : ∫ x, f x ∂(two e a b) = (1-e) * f a + e * f b := by
  unfold two
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp)) ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
  simp

lemma two_ae {e a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ᵐ x ∂(two e a b), 0 ≤ x := by
  unfold two
  rw [ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · rw [ae_dirac_eq]; exact ha
  · rw [ae_dirac_eq]; exact hb

set_option maxHeartbeats 1600000 in
/-- **Sharpness.** For every `δ > 0` there are three independent nonnegative offers for which no order and no stopping rule
earns more than `(4/5 + δ)` times the expected maximum. -/
theorem sharp {δ : ℝ} (hδ : 0 < δ) : ∃ (P : Measure (Fin 3 → ℝ)) (_ : IsProbabilityMeasure P) (X : Fin 3 → (Fin 3 → ℝ) → ℝ), Offers P X ∧
    0 < ∫ ω, max (X 0 ω) (max (X 1 ω) (X 2 ω)) ∂P ∧
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ (S₁ : Set ℝ) (S₂ : Set (ℝ × ℝ)) (S₃ : Set (ℝ × ℝ × ℝ)), MeasurableSet S₁ → MeasurableSet S₂ → MeasurableSet S₃ →
      ∫ ω, rule X i j k S₁ S₂ S₃ ω ∂P ≤ (4/5 + δ) * ∫ ω, max (X 0 ω) (max (X 1 ω) (X 2 ω)) ∂P := by
  obtain ⟨e, he⟩ : ∃ e, e = min δ (1/2) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact lt_min hδ (by norm_num)
  have e1 : e ≤ 1/2 := by rw [he]; exact min_le_right _ _
  have ed : e ≤ δ := by rw [he]; exact min_le_left _ _
  obtain ⟨b, hb⟩ : ∃ b, b = 1/2 + 1/(2*e) := ⟨_, rfl⟩
  have eb : e*b = e/2 + 1/2 := by rw [hb]; field_simp
  have b1 : 1 ≤ b := by
    by_contra hn; push Not at hn
    have := mul_lt_mul_of_pos_left hn e0
    linarith
  let μ : Fin 3 → Measure ℝ := ![two (1/2) 0 1, two e (1/2) b, two 0 0 0]
  haveI : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i; fin_cases i
    · exact two_prob (by norm_num) (by norm_num)
    · exact two_prob e0.le (by linarith)
    · exact two_prob le_rfl zero_le_one
  have hint : ∀ (i : Fin 3) (f : ℝ → ℝ), Integrable f (μ i) := by
    intro i f; fin_cases i <;> exact two_int f
  obtain ⟨X, hX⟩ : ∃ X : Fin 3 → (Fin 3 → ℝ) → ℝ, X = fun i ω => ω i := ⟨_, rfl⟩
  have mp : ∀ i, MeasurePreserving (X i) (Measure.pi μ) (μ i) := by rw [hX]; exact fun i => measurePreserving_eval μ i
  have E : ∀ (i : Fin 3) (f : ℝ → ℝ), Measurable f → ∫ ω, f (X i ω) ∂(Measure.pi μ) = ∫ x, f x ∂(μ i) := by
    intro i f hf
    rw [← (mp i).map_eq, integral_map (mp i).measurable.aemeasurable hf.aestronglyMeasurable]
  have I0 : ∀ f : ℝ → ℝ, Measurable f → ∫ ω, f (X 0 ω) ∂(Measure.pi μ) = 1/2 * f 0 + 1/2 * f 1 := by
    intro f hf; rw [E 0 f hf]; show ∫ x, f x ∂(two (1/2) 0 1) = _; rw [two_integral (by norm_num) (by norm_num)]; norm_num
  have I1 : ∀ f : ℝ → ℝ, Measurable f → ∫ ω, f (X 1 ω) ∂(Measure.pi μ) = (1-e) * f (1/2) + e * f b := by
    intro f hf; rw [E 1 f hf]; exact two_integral e0.le (by linarith) f
  have I2 : ∀ f : ℝ → ℝ, Measurable f → ∫ ω, f (X 2 ω) ∂(Measure.pi μ) = f 0 := by
    intro f hf; rw [E 2 f hf]; show ∫ x, f x ∂(two 0 0 0) = _; rw [two_integral le_rfl zero_le_one]; ring
  have off : Offers (Measure.pi μ) X := by
    refine ⟨fun i => (mp i).measurable, fun i => (mp i).integrable_comp_of_integrable (hint i id), fun i => ?_, ?_⟩
    · have : ∀ᵐ x ∂(μ i), 0 ≤ x := by
        fin_cases i
        · exact two_ae le_rfl zero_le_one
        · exact two_ae (by norm_num) (by linarith)
        · exact two_ae le_rfl le_rfl
      exact (mp i).quasiMeasurePreserving.ae this
    · rw [hX]; exact iIndepFun_pi (X := fun (_ : Fin 3) (x : ℝ) => x) (fun i => aemeasurable_id)
  have mc : ∀ t : ℝ, Measurable fun x : ℝ => max x t := fun t => measurable_id.max measurable_const
  have T0 : ∀ t, TT (Measure.pi μ) (X 0) t = 1/2 * max 0 t + 1/2 * max 1 t := fun t => I0 _ (mc t)
  have T1 : ∀ t, TT (Measure.pi μ) (X 1) t = (1-e) * max (1/2) t + e * max b t := fun t => I1 _ (mc t)
  have T2 : ∀ t, TT (Measure.pi μ) (X 2) t = max 0 t := fun t => I2 _ (mc t)
  have m0 : ∫ ω, X 0 ω ∂(Measure.pi μ) = 1/2 := by have := I0 id measurable_id; simpa using this
  have m1 : ∫ ω, X 1 ω ∂(Measure.pi μ) = 1 := by have := I1 id measurable_id; simp only [id] at this; rw [this, eb]; ring
  have m2 : ∫ ω, X 2 ω ∂(Measure.pi μ) = 0 := I2 id measurable_id
  -- the expected maximum
  have hM : 5/4 - e/4 ≤ ∫ ω, max (X 0 ω) (max (X 1 ω) (X 2 ω)) ∂(Measure.pi μ) := by
    have le1 : ∫ ω, max (X 0 ω) (X 1 ω) ∂(Measure.pi μ) ≤ ∫ ω, max (X 0 ω) (max (X 1 ω) (X 2 ω)) ∂(Measure.pi μ) :=
      integral_mono (int_max (off.int 0) (off.int 1)) (int_max (off.int 0) (int_max (off.int 1) (off.int 2))) fun ω => max_le_max le_rfl (le_max_left _ _)
    refine le_trans (le_of_eq ?_) le1
    have fr := freeze (off.meas 0) (off.meas 1) (off.indep.indepFun (by decide : (0:Fin 3) ≠ 1)) (measurable_fst.max measurable_snd) (int_max (off.int 0) (off.int 1))
    have fr' : ∫ ω, max (X 0 ω) (X 1 ω) ∂(Measure.pi μ) = ∫ ω, ∫ ω', max (X 0 ω) (X 1 ω') ∂(Measure.pi μ) ∂(Measure.pi μ) := fr
    have inner : ∀ s : ℝ, ∫ ω', max s (X 1 ω') ∂(Measure.pi μ) = (1-e) * max s (1/2) + e * max s b := fun s => I1 _ (measurable_const.max measurable_id)
    rw [fr']
    simp only [inner]
    rw [I0 (fun s => (1-e) * max s (1/2) + e * max s b) (((measurable_id.max measurable_const).const_mul _).add ((measurable_id.max measurable_const).const_mul _))]
    rw [max_eq_right (by norm_num : (0:ℝ) ≤ 1/2), max_eq_right (by linarith : (0:ℝ) ≤ b), max_eq_left (by norm_num : (1/2:ℝ) ≤ 1), max_eq_right b1]
    linarith
  refine ⟨Measure.pi μ, inferInstance, X, off, by linarith, ?_⟩
  intro i j k hij hik hjk S₁ S₂ S₃ h1 h2 h3
  refine (rule_le off hij hik hjk h1 h2 h3).trans ?_
  have one : TT (Measure.pi μ) (X i) (TT (Measure.pi μ) (X j) (∫ ω, X k ω ∂(Measure.pi μ))) = 1 := by
    have a1 : TT (Measure.pi μ) (X 1) 0 = 1 := by
      rw [T1, max_eq_left (by norm_num : (0:ℝ) ≤ 1/2), max_eq_left (by linarith : (0:ℝ) ≤ b), eb]; ring
    have a2 : TT (Measure.pi μ) (X 1) (1/2) = 1 := by
      rw [T1, max_self, max_eq_left (by linarith : (1/2:ℝ) ≤ b), eb]; ring
    have a3 : TT (Measure.pi μ) (X 0) 1 = 1 := by rw [T0]; norm_num
    have a4 : TT (Measure.pi μ) (X 0) 0 = 1/2 := by rw [T0]; norm_num
    have a5 : TT (Measure.pi μ) (X 2) 1 = 1 := by rw [T2]; norm_num
    have a6 : TT (Measure.pi μ) (X 2) (1/2) = 1/2 := by rw [T2]; norm_num
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | skip
    · show TT _ (X 0) (TT _ (X 1) (∫ ω, X 2 ω ∂_)) = 1; rw [m2, a1, a3]
    · show TT _ (X 0) (TT _ (X 2) (∫ ω, X 1 ω ∂_)) = 1; rw [m1, a5, a3]
    · show TT _ (X 1) (TT _ (X 0) (∫ ω, X 2 ω ∂_)) = 1; rw [m2, a4, a2]
    · show TT _ (X 1) (TT _ (X 2) (∫ ω, X 0 ω ∂_)) = 1; rw [m0, a6, a2]
    · show TT _ (X 2) (TT _ (X 0) (∫ ω, X 1 ω ∂_)) = 1; rw [m1, a3, a5]
    · show TT _ (X 2) (TT _ (X 1) (∫ ω, X 0 ω ∂_)) = 1; rw [m0, a2, a5]
  rw [one]
  have : 1 ≤ (4/5+e)*(5/4-e/4) := by nlinarith
  have h5 : (4/5+e)*(5/4-e/4) ≤ (4/5+δ)*(5/4-e/4) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h6 := mul_le_mul_of_nonneg_left hM (show 0 ≤ 4/5+δ by linarith)
  linarith
end ThreeOffers
