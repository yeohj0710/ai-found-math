import Grammar.Expo2
import Grammar.GFamily

/-! # Both kinds of covers in one form, and `γ ≤ 2 g` -/

open Classical Finset

namespace Grammar

variable {α : Type} {T : List α}

/-- covers of total size `O(h)` exist for all geometric scales -/
def HB (T : List α) (h : ℝ) : Prop :=
  ∀ (s m : ℕ → ℕ) (N A : ℕ), (∀ i, 0 < s i) → (∀ i, s i ≤ m i) → (∀ i, 3 * s i ≤ 2 * s (i + 1)) →
    (∀ i, i < N → s i ≤ T.length) →
    (∀ x, ((range N).filter fun i => s i ≤ x ∧ x ≤ 2 * m i).card ≤ A) →
    ∃ I : ℕ → Finset (List α), (∀ i, Covers T (s i) (m i) (I i)) ∧
      ∑ i ∈ range N, ((I i).card : ℝ) ≤ (10 * A + 12) * h

theorem hb_g (h0 : T ≠ []) : HB T (smallest T) := fun s m N A h1 h2 h3 _ h5 => gcovers h0 s m h1 h2 h3 N A h5

theorem hb_delta (h0 : T ≠ []) : HB T (2 * (delta T * ell T.length (delta T))) := by
  intro s m N A h1 h2 h3 h4 _
  have hm : ∀ i, 0 < m i := fun i => (h1 i).trans_le (h2 i)
  choose J j1 j2 j3 using fun i => cover h0 (hm i)
  have hsi : ∀ i, ((3:ℝ) / 2) ^ i ≤ s i := by
    intro i
    induction i with
    | zero => simpa using (show (1:ℝ) ≤ s 0 by exact_mod_cast h1 0)
    | succ i ih =>
      have : (3:ℝ) * s i ≤ 2 * s (i + 1) := by exact_mod_cast h3 i
      rw [pow_succ]; linarith
  refine ⟨fun i => (J i).image fun a => sub T a (min (2 * m i) (T.length - a)), fun i => ⟨fun x hx => ?_, fun y hy hym => ?_⟩, ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    refine ⟨sub_infix _ _ _, ?_⟩
    unfold sub; simp
  · obtain ⟨p, p1, p2⟩ := infix_pos hy
    obtain ⟨a, ha, o, o1, o2, o3⟩ := j3 i p y.length hym p1
    refine ⟨[], y, rfl, Pc.small (by simpa using h1 i), Pc.in_ (h1 i) (mem_image_of_mem _ ha) ?_⟩
    rw [← p2, ← o3, ← sub_sub T (k := min (2 * m i) (T.length - a)) (by omega)]
    exact sub_infix _ _ _
  · have hd := one_delta h0
    have hl : 1 ≤ ell T.length (delta T) := by
      unfold ell
      have := Real.log_nonneg ((one_le_div (by linarith : 0 < delta T)).2 (delta_length T)); linarith
    have key := cover_sum h0 (β := 3 / 2) le_rfl N (fun i => ((J i).card : ℝ)) (fun i _ => j1 i)
      (fun i _ => (j2 i).trans ?_) (fun i hi => (hsi i).trans (by exact_mod_cast h4 i hi))
    · refine (sum_le_sum fun i _ => ?_).trans (key.trans ?_)
      · exact_mod_cast card_image_le
      · have h5 : 0 ≤ delta T * ell T.length (delta T) := by positivity
        have h6 : (0:ℝ) ≤ A := Nat.cast_nonneg _
        nlinarith [mul_nonneg h6 h5]
    · have h5 : ((3:ℝ) / 2) ^ i ≤ m i := (hsi i).trans (by exact_mod_cast h2 i)
      have h6 : (0:ℝ) < (3 / 2) ^ i := by positivity
      gcongr

/-! ## Attractors from grammars -/

/-- the split points of fixed occurrences form an attractor -/
theorem closed_attractor {V : Finset (List α)} {sp : List α → List α × List α} (h : Closed V sp) (hT : T ∈ V)
    (hV : ∀ w ∈ V, w <:+: T) : gamma T ≤ V.card := by
  have hocc : ∀ w : List α, ∃ b, w ∈ V → b + w.length ≤ T.length ∧ sub T b w.length = w := by
    intro w
    by_cases hw : w ∈ V
    · obtain ⟨b, h1, h2⟩ := infix_pos (hV w hw); exact ⟨b, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hw⟩
  choose occ hocc using hocc
  let f : List α → ℕ := fun w => if 2 ≤ w.length then occ w + (sp w).1.length else occ w
  refine (gamma_le (Γ := V.image f) ?_).trans card_image_le
  have key : ∀ (k : ℕ) (w : List α), w.length ≤ k → w ∈ V → ∀ y, y ≠ [] → y <:+: w →
      ∃ b, (T.drop b).take y.length = y ∧ ∃ p ∈ V.image f, b ≤ p ∧ p < b + y.length := by
    intro k
    induction k with
    | zero =>
      intro w h1 _ y hy hi
      have := hi.length_le
      exact absurd (List.length_eq_zero_iff.1 (by omega)) hy
    | succ k ih =>
      intro w h1 hw y hy hi
      have hyl := List.length_pos_iff.2 hy
      obtain ⟨o1, o2⟩ := hocc w hw
      by_cases h2 : 2 ≤ w.length
      · obtain ⟨e, hu, hv, n1, n2⟩ := h.split w hw h2
        obtain ⟨l1, l2, l3⟩ := h.len hw h2
        obtain ⟨a, b, hab⟩ := hi
        have hab' := hab
        rw [e] at hab
        rcases List.append_eq_append_iff.1 (show a ++ y ++ b = (sp w).1 ++ (sp w).2 from hab) with
          ⟨t, t1, t2⟩ | ⟨t, t1, t2⟩
        · exact ih _ (by omega) hu y hy ⟨a, t, t1.symm⟩
        · rcases List.append_eq_append_iff.1 (show a ++ y = (sp w).1 ++ t from t1) with ⟨t', r1, r2⟩ | ⟨t', r1, r2⟩
          · by_cases ht : t = []
            · subst ht
              rw [List.append_nil] at r2
              exact ih _ (by omega) hu y hy ⟨a, [], by rw [r2, List.append_nil]; exact r1.symm⟩
            have q1 := congrArg List.length r1
            have q2 := congrArg List.length r2
            have q3 := congrArg List.length hab'
            have q4 := List.length_pos_iff.2 ht
            simp only [List.length_append] at q1 q2 q3
            refine ⟨occ w + a.length, ?_, _, mem_image_of_mem f hw, ?_⟩
            · have := sub_sub T (a := occ w) (k := w.length) (i := a.length) (l := y.length) (by omega)
              rw [o2] at this
              refine this.symm.trans ?_
              unfold sub
              rw [← hab', List.append_assoc, List.drop_left, List.take_left]
            · simp only [f, if_pos h2]; omega
          · exact ih _ (by omega) hv y hy ⟨t', b, by rw [← r2, ← t2]⟩
      · have hl := hi.length_le
        have : y = w := hi.eq_of_length (by omega)
        subst this
        exact ⟨occ y, o2, _, mem_image_of_mem f hw, by simp only [f, if_neg h2]; omega⟩
  exact fun y hy hi => key T.length T le_rfl hT y hy hi

theorem gamma_le_g (h0 : T ≠ []) : gamma T ≤ 2 * smallest T := by
  obtain ⟨V, sp, hc, hTV, hV, hcard⟩ := closed_family h0
  exact (closed_attractor hc hTV hV).trans hcard

end Grammar
