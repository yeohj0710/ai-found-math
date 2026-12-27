import ThreeOffers.Combine

/-! Independent offers, threshold rules, and the four-fifths theorem. -/

open MeasureTheory ProbabilityTheory
set_option linter.all false
namespace ThreeOffers
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `T_U(t) = E max (U, t)`, the value of seeing `U` when `t` is what can be had afterwards -/
noncomputable def TT (P : Measure Ω) (U : Ω → ℝ) (t : ℝ) : ℝ := ∫ ω, max (U ω) t ∂P

lemma int_max {U W : Ω → ℝ} (hU : Integrable U P) (hW : Integrable W P) : Integrable (fun ω => max (U ω) (W ω)) P := hU.sup hW
lemma int_maxc {U : Ω → ℝ} (hU : Integrable U P) (t : ℝ) : Integrable (fun ω => max (U ω) t) P := hU.sup (integrable_const t)

lemma TT_val {U : Ω → ℝ} (hU : Integrable U P) : Val (TT P U) where
  mono a t h := integral_mono (int_maxc hU a) (int_maxc hU t) fun ω => max_le_max le_rfl h
  exc a t h := by
    have h1 : ∀ s : ℝ, TT P U s - s = ∫ ω, (max (U ω) s - s) ∂P := by
      intro s; rw [integral_sub (int_maxc hU s) (integrable_const s)]; simp [TT]
    rw [h1, h1]
    refine integral_mono ((int_maxc hU t).sub (integrable_const t)) ((int_maxc hU a).sub (integrable_const a)) fun ω => ?_
    show max (U ω) t - t ≤ max (U ω) a - a
    rcases max_cases (U ω) t with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · have := le_max_left (U ω) a; linarith
    · have := le_max_right (U ω) a; linarith
  conv a t b h1 h2 := by
    unfold TT
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((int_maxc hU a).const_mul _) ((int_maxc hU b).const_mul _)]
    refine integral_mono ((int_maxc hU t).const_mul _) (((int_maxc hU a).const_mul _).add ((int_maxc hU b).const_mul _)) fun ω => ?_
    show (b-a) * max (U ω) t ≤ (b-t) * max (U ω) a + (t-a) * max (U ω) b
    have e1 := mul_le_mul_of_nonneg_left (le_max_left (U ω) a) (sub_nonneg.2 h2)
    have e2 := mul_le_mul_of_nonneg_left (le_max_right (U ω) a) (sub_nonneg.2 h2)
    have e3 := mul_le_mul_of_nonneg_left (le_max_left (U ω) b) (sub_nonneg.2 h1)
    have e4 := mul_le_mul_of_nonneg_left (le_max_right (U ω) b) (sub_nonneg.2 h1)
    rcases max_cases (U ω) t with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  ge t := by
    have : ∫ ω, t ∂P ≤ ∫ ω, max (U ω) t ∂P := integral_mono (integrable_const t) (int_maxc hU t) fun ω => le_max_right _ _
    simpa [TT] using this

/-- Fubini for independent variables -/
lemma freeze {U W : Ω → ℝ} (hU : Measurable U) (hW : Measurable W) (hi : IndepFun U W P) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => f (U ω, W ω)) P) : ∫ ω, f (U ω, W ω) ∂P = ∫ ω, ∫ ω', f (U ω, W ω') ∂P ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable).1 hi
  haveI : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (P.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have h2 : Integrable f ((P.map U).prod (P.map W)) := by
    rw [← hmap]; exact (integrable_map_measure hf.aestronglyMeasurable (hU.prodMk hW).aemeasurable).2 hint
  have h3 : ∫ ω, f (U ω, W ω) ∂P = ∫ z, f z ∂(P.map fun ω => (U ω, W ω)) :=
    (integral_map (hU.prodMk hW).aemeasurable hf.aestronglyMeasurable).symm
  rw [h3, hmap, integral_prod _ h2]
  rw [integral_map hU.aemeasurable h2.integral_prod_left.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact integral_map hW.aemeasurable (hf.comp measurable_prodMk_left).aestronglyMeasurable

/-- accept `U` if it is at least the mean of `W`, otherwise take `W` -/
lemma stop {U W : Ω → ℝ} (hU : Measurable U) (hW : Measurable W) (iU : Integrable U P) (iW : Integrable W P) (hi : IndepFun U W P) {t : ℝ}
    (ht : ∫ ω, W ω ∂P = t) :
    Integrable (fun ω => if t ≤ U ω then U ω else W ω) P ∧ ∫ ω, (if t ≤ U ω then U ω else W ω) ∂P = TT P U t := by
  have hf : Measurable (fun z : ℝ × ℝ => if t ≤ z.1 then z.1 else z.2) :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_fst measurable_snd
  have hint : Integrable (fun ω => if t ≤ U ω then U ω else W ω) P := by
    refine (iU.abs.add iW.abs).mono' (hf.comp (hU.prodMk hW)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    show ‖(if t ≤ U ω then U ω else W ω)‖ ≤ |U ω| + |W ω|
    rw [Real.norm_eq_abs]
    have := abs_nonneg (U ω); have := abs_nonneg (W ω)
    split_ifs <;> linarith
  refine ⟨hint, ?_⟩
  rw [freeze hU hW hi hf hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  show ∫ ω', (if t ≤ U ω then U ω else W ω') ∂P = max (U ω) t
  by_cases h : t ≤ U ω
  · simp [h]
  · simp only [h, if_false]; rw [ht, max_eq_right (le_of_not_ge h)]

/-- `U` may be replaced by a law on three points -/
lemma rep {U W : Ω → ℝ} (hU : Measurable U) (hW : Measurable W) (iU : Integrable U P) (iW : Integrable W P) (hi : IndepFun U W P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ W ω) {d A B m c : ℝ} (hb : Bd (TT P U) d A B m c) :
    ∫ ω, max (U ω) (W ω) ∂P ≤ d + (A * ∫ ω, max 0 (W ω) ∂P + (B-A) * ∫ ω, max m (W ω) ∂P + (1-B) * ∫ ω, max c (W ω) ∂P) := by
  have hf : Measurable (fun z : ℝ × ℝ => max z.2 z.1) := measurable_snd.max measurable_fst
  have e := freeze hW hU hi.symm hf (int_max iU iW)
  have i : ∀ a : ℝ, Integrable (fun ω => max a (W ω)) P := fun a => (integrable_const a).sup iW
  have e2 : d + (A * ∫ ω, max 0 (W ω) ∂P + (B-A) * ∫ ω, max m (W ω) ∂P + (1-B) * ∫ ω, max c (W ω) ∂P)
      = ∫ ω, (d + (A * max 0 (W ω) + (B-A) * max m (W ω) + (1-B) * max c (W ω))) ∂P := by
    have j0 : Integrable (fun ω => A * max 0 (W ω)) P := (i 0).const_mul _
    have j1 : Integrable (fun ω => (B-A) * max m (W ω)) P := (i m).const_mul _
    have j2 : Integrable (fun ω => (1-B) * max c (W ω)) P := (i c).const_mul _
    have j3 : Integrable (fun ω => A * max 0 (W ω) + (B-A) * max m (W ω)) P := j0.add j1
    have j4 : Integrable (fun ω => A * max 0 (W ω) + (B-A) * max m (W ω) + (1-B) * max c (W ω)) P := j3.add j2
    rw [integral_add (integrable_const d) j4, integral_add j3 j2, integral_add j0 j1, integral_const_mul, integral_const_mul, integral_const_mul]
    simp
  show ∫ ω, max (U ω) (W ω) ∂P ≤ _
  rw [e2]
  have e' : ∫ ω, max (U ω) (W ω) ∂P = ∫ ω, TT P U (W ω) ∂P := e
  rw [e']
  refine integral_mono_ae ?_ ((integrable_const d).add ((((i 0).const_mul _).add ((i m).const_mul _)).add ((i c).const_mul _))) ?_
  · -- integrability of the inner integral
    have hb1 : ∀ s : ℝ, |TT P U s| ≤ (∫ ω, |U ω| ∂P) + |s| := by
      intro s
      have h1 : (∫ ω, |U ω| ∂P) + |s| = ∫ ω, (|U ω| + |s|) ∂P := by rw [integral_add iU.abs (integrable_const _)]; simp
      rw [h1]
      refine (abs_integral_le_integral_abs).trans (integral_mono (int_maxc iU s).abs (iU.abs.add (integrable_const _)) fun ω => ?_)
      show |max (U ω) s| ≤ |U ω| + |s|
      have := abs_nonneg (U ω); have := abs_nonneg s
      rcases max_choice (U ω) s with e | e <;> rw [e] <;> linarith
    have hm : Monotone (TT P U) := fun a b h => (TT_val iU).mono a b h
    refine ((integrable_const (∫ ω, |U ω| ∂P)).add iW.abs).mono' (hm.measurable.comp hW).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    exact hb1 (W ω)
  · filter_upwards [h0] with ω hω using hb (W ω) hω

/-- three independent offers -/
structure Offers (P : Measure Ω) (X : Fin 3 → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  int : ∀ i, Integrable (X i) P
  nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω
  indep : iIndepFun X P

variable {X : Fin 3 → Ω → ℝ}

lemma Offers.pair (h : Offers P X) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    IndepFun (X i) (fun ω => f (X j ω, X k ω)) P := by
  have := (h.indep.indepFun_prodMk h.meas j k i hij.symm hik.symm).symm
  exact this.comp measurable_id hf

lemma Offers.mix (h : Offers P X) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Mix (TT P (X i)) (TT P (X j)) (TT P (X k)) (∫ ω, max (X i ω) (max (X j ω) (X k ω)) ∂P) := by
  intro d A B m c d' A' B' m' c' a1 a2 a3 b1 b2 b3 m0 c0 m0' c0' hb hb'
  have s1 := rep (h.meas i) ((h.meas j).max (h.meas k)) (h.int i) (int_max (h.int j) (h.int k))
    (h.pair hij hik (f := fun z => max z.1 z.2) (measurable_fst.max measurable_snd))
    (by filter_upwards [h.nonneg j] with ω hω using hω.trans (le_max_left _ _)) hb
  have s2 : ∀ a : ℝ, 0 ≤ a → ∫ ω, max a (max (X j ω) (X k ω)) ∂P ≤
      d' + (A' * TT P (X k) (max a 0) + (B'-A') * TT P (X k) (max a m') + (1-B') * TT P (X k) (max a c')) := by
    intro a ha
    have t := rep (h.meas j) (measurable_const.max (h.meas k)) (h.int j) ((integrable_const a).sup (h.int k))
      ((h.indep.indepFun hjk).comp measurable_id (measurable_const.max measurable_id : Measurable fun z : ℝ => max a z))
      (Filter.Eventually.of_forall fun ω => ha.trans (le_max_left _ _)) hb'
    have e1 : ∀ b : ℝ, ∫ ω, max b (max a (X k ω)) ∂P = TT P (X k) (max a b) := by
      intro b; unfold TT; congr 1; ext ω; rw [max_comm (X k ω), ← max_assoc, max_comm b a]
    have e2 : ∫ ω, max a (max (X j ω) (X k ω)) ∂P = ∫ ω, max (X j ω) (max a (X k ω)) ∂P := by
      congr 1; ext ω; rw [max_left_comm]
    rw [e2]
    have t' := t
    rw [← e1, ← e1, ← e1]
    exact t'
  have g1 := mul_le_mul_of_nonneg_left (s2 0 le_rfl) a1
  have g2 := mul_le_mul_of_nonneg_left (s2 m m0) (sub_nonneg.2 a2)
  have g3 := mul_le_mul_of_nonneg_left (s2 c c0) (sub_nonneg.2 a3)
  refine s1.trans ?_
  linarith

/-- what the player gets: order `i, j, k`, accept the first offer if it is at least `s`, the second if it is at least `t`, else take the third -/
noncomputable def payoff (X : Fin 3 → Ω → ℝ) (i j k : Fin 3) (s t : ℝ) (ω : Ω) : ℝ :=
  if s ≤ X i ω then X i ω else if t ≤ X j ω then X j ω else X k ω

lemma Offers.payoff_eq (h : Offers P X) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∫ ω, payoff X i j k (TT P (X j) (∫ ω, X k ω ∂P)) (∫ ω, X k ω ∂P) ω ∂P = TT P (X i) (TT P (X j) (∫ ω, X k ω ∂P)) := by
  obtain ⟨i1, e1⟩ := stop (h.meas j) (h.meas k) (h.int j) (h.int k) (h.indep.indepFun hjk) rfl
  have hf : Measurable (fun z : ℝ × ℝ => if (∫ ω, X k ω ∂P) ≤ z.1 then z.1 else z.2) :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_fst measurable_snd
  exact (stop (h.meas i) (hf.comp ((h.meas j).prodMk (h.meas k))) (h.int i) i1 (h.pair hij hik hf) e1).2

/-- **Four fifths for three offers.** For three independent nonnegative integrable offers with known laws there are an order and two thresholds
such that the expected payoff is at least `4/5` of the expected maximum. -/
theorem four_fifths (h : Offers P X) : ∃ (i j k : Fin 3) (s t : ℝ), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    4/5 * ∫ ω, max (X 0 ω) (max (X 1 ω) (X 2 ω)) ∂P ≤ ∫ ω, payoff X i j k s t ω ∂P := by
  have t0 : ∀ i, TT P (X i) 0 = ∫ ω, X i ω ∂P := by
    intro i; refine integral_congr_ae ?_
    filter_upwards [h.nonneg i] with ω hω using max_eq_left hω
  have n0 : ∀ i, 0 ≤ TT P (X i) 0 := fun i => (TT_val (h.int i)).ge 0
  have hv : ∀ i, Val (TT P (X i)) := fun i => TT_val (h.int i)
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ ω, max (X 0 ω) (max (X 1 ω) (X 2 ω)) ∂P := ⟨_, rfl⟩
  have mix : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → Mix (TT P (X i)) (TT P (X j)) (TT P (X k)) M := by
    intro i j k hij hik hjk
    have e : M = ∫ ω, max (X i ω) (max (X j ω) (X k ω)) ∂P := by
      rw [hM]; congr 1; ext ω
      fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | skip
      · rfl
      · show max (X 0 ω) (max (X 1 ω) (X 2 ω)) = max (X 0 ω) (max (X 2 ω) (X 1 ω)); rw [max_comm (X 1 ω)]
      · show max (X 0 ω) (max (X 1 ω) (X 2 ω)) = max (X 1 ω) (max (X 0 ω) (X 2 ω)); rw [max_left_comm]
      · show max (X 0 ω) (max (X 1 ω) (X 2 ω)) = max (X 1 ω) (max (X 2 ω) (X 0 ω)); rw [max_left_comm, max_comm (X 0 ω)]
      · show max (X 0 ω) (max (X 1 ω) (X 2 ω)) = max (X 2 ω) (max (X 0 ω) (X 1 ω)); rw [← max_assoc, max_comm]
      · show max (X 0 ω) (max (X 1 ω) (X 2 ω)) = max (X 2 ω) (max (X 1 ω) (X 0 ω)); rw [← max_assoc, max_comm, max_comm (X 0 ω)]
    rw [e]; exact h.mix hij hik hjk
  rw [← hM]
  -- a lower bound `V` for the best payoff suffices
  by_contra hcon
  push Not at hcon
  have ub : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → TT P (X i) (TT P (X j) (TT P (X k) 0)) < 4/5*M := by
    intro i j k hij hik hjk
    have := hcon i j k (TT P (X j) (∫ ω, X k ω ∂P)) (∫ ω, X k ω ∂P) hij hik hjk
    rw [h.payoff_eq hij hik hjk] at this
    rw [t0 k]; exact this
  obtain ⟨c0, hc0⟩ : ∃ c, c = max (TT P (X 1) (TT P (X 2) 0)) (TT P (X 2) (TT P (X 1) 0)) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c, c = max (TT P (X 0) (TT P (X 2) 0)) (TT P (X 2) (TT P (X 0) 0)) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = max (TT P (X 0) (TT P (X 1) 0)) (TT P (X 1) (TT P (X 0) 0)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = max (TT P (X 0) c0) (max (TT P (X 1) c1) (TT P (X 2) c2)) := ⟨_, rfl⟩
  have u0 : TT P (X 0) c0 < 4/5*M := by
    rw [hc0]; rcases max_choice (TT P (X 1) (TT P (X 2) 0)) (TT P (X 2) (TT P (X 1) 0)) with e | e <;> rw [e] <;> exact ub _ _ _ (by decide) (by decide) (by decide)
  have u1 : TT P (X 1) c1 < 4/5*M := by
    rw [hc1]; rcases max_choice (TT P (X 0) (TT P (X 2) 0)) (TT P (X 2) (TT P (X 0) 0)) with e | e <;> rw [e] <;> exact ub _ _ _ (by decide) (by decide) (by decide)
  have u2 : TT P (X 2) c2 < 4/5*M := by
    rw [hc2]; rcases max_choice (TT P (X 0) (TT P (X 1) 0)) (TT P (X 1) (TT P (X 0) 0)) with e | e <;> rw [e] <;> exact ub _ _ _ (by decide) (by decide) (by decide)
  have uV : V < 4/5*M := by rw [hV]; exact max_lt u0 (max_lt u1 u2)
  have v0 : TT P (X 0) c0 ≤ V := by rw [hV]; exact le_max_left _ _
  have v1 : TT P (X 1) c1 ≤ V := by rw [hV]; exact (le_max_left _ _).trans (le_max_right _ _)
  have v2 : TT P (X 2) c2 ≤ V := by rw [hV]; exact (le_max_right _ _).trans (le_max_right _ _)
  have k01 : TT P (X 1) (TT P (X 2) 0) ≤ c0 := by rw [hc0]; exact le_max_left _ _
  have k02 : TT P (X 2) (TT P (X 1) 0) ≤ c0 := by rw [hc0]; exact le_max_right _ _
  have k10 : TT P (X 0) (TT P (X 2) 0) ≤ c1 := by rw [hc1]; exact le_max_left _ _
  have k12 : TT P (X 2) (TT P (X 0) 0) ≤ c1 := by rw [hc1]; exact le_max_right _ _
  have k20 : TT P (X 0) (TT P (X 1) 0) ≤ c2 := by rw [hc2]; exact le_max_left _ _
  have k21 : TT P (X 1) (TT P (X 0) 0) ≤ c2 := by rw [hc2]; exact le_max_right _ _
  clear hc0 hc1 hc2 hV ub hcon
  have key : 4*M ≤ 5*V := by
    obtain ⟨d0, e0⟩ : ∃ d, d = min (min (V-c0) (TT P (X 0) 0)) (min (c1-TT P (X 2) 0) (c2-TT P (X 1) 0)) := ⟨_, rfl⟩
    obtain ⟨d1, e1⟩ : ∃ d, d = min (min (V-c1) (TT P (X 1) 0)) (min (c0-TT P (X 2) 0) (c2-TT P (X 0) 0)) := ⟨_, rfl⟩
    obtain ⟨d2, e2⟩ : ∃ d, d = min (min (V-c2) (TT P (X 2) 0)) (min (c0-TT P (X 1) 0) (c1-TT P (X 0) 0)) := ⟨_, rfl⟩
    have e0' : d0 = min (min (V-c0) (TT P (X 0) 0)) (min (c2-TT P (X 1) 0) (c1-TT P (X 2) 0)) := by rw [e0]; exact congrArg _ (min_comm _ _)
    have e1' : d1 = min (min (V-c1) (TT P (X 1) 0)) (min (c2-TT P (X 0) 0) (c0-TT P (X 2) 0)) := by rw [e1]; exact congrArg _ (min_comm _ _)
    have e2' : d2 = min (min (V-c2) (TT P (X 2) 0)) (min (c1-TT P (X 0) 0) (c0-TT P (X 1) 0)) := by rw [e2]; exact congrArg _ (min_comm _ _)
    rcases le_total d0 d1 with a | a
    · rcases le_total d1 d2 with b | b
      · exact det (hv 0) (hv 1) (hv 2) (mix 0 1 2 (by decide) (by decide) (by decide)) (n0 0) (n0 1) (n0 2) k01 k02 k10 k12 k20 k21 v0 v1 v2 e0 e1 e2 a b
      rcases le_total d0 d2 with c | c
      · exact det (hv 0) (hv 2) (hv 1) (mix 0 2 1 (by decide) (by decide) (by decide)) (n0 0) (n0 2) (n0 1) k02 k01 k20 k21 k10 k12 v0 v2 v1 e0' e2 e1 c b
      · exact det (hv 2) (hv 0) (hv 1) (mix 2 0 1 (by decide) (by decide) (by decide)) (n0 2) (n0 0) (n0 1) k20 k21 k02 k01 k12 k10 v2 v0 v1 e2 e0' e1' c a
    · rcases le_total d0 d2 with b | b
      · exact det (hv 1) (hv 0) (hv 2) (mix 1 0 2 (by decide) (by decide) (by decide)) (n0 1) (n0 0) (n0 2) k10 k12 k01 k02 k21 k20 v1 v0 v2 e1 e0 e2' a b
      rcases le_total d1 d2 with c | c
      · exact det (hv 1) (hv 2) (hv 0) (mix 1 2 0 (by decide) (by decide) (by decide)) (n0 1) (n0 2) (n0 0) k12 k10 k21 k20 k01 k02 v1 v2 v0 e1' e2' e0 c b
      · exact det (hv 2) (hv 1) (hv 0) (mix 2 1 0 (by decide) (by decide) (by decide)) (n0 2) (n0 1) (n0 0) k21 k20 k12 k10 k02 k01 v2 v1 v0 e2' e1' e0' c a
  linarith
end ThreeOffers
