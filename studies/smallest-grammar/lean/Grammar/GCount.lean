import Grammar.GCover

/-! # The covers of all scales have total size `O(g)` -/

open Classical Finset

namespace Grammar

variable {α : Type} {V : Finset (List α)} {sp : List α → List α × List α}

/-- reciprocals of a geometrically growing sequence -/
theorem recip_sum (s : ℕ → ℕ) (hs : ∀ i, 0 < s i) (hg : ∀ i, 3 * s i ≤ 2 * s (i + 1)) (j d : ℕ) :
    ∑ i ∈ range d, (1:ℝ) / s (j + i) ≤ 3 / s j := by
  induction d generalizing j with
  | zero => simp; positivity
  | succ d ih =>
    rw [sum_range_succ']
    have h1 := ih (j + 1)
    have h2 : (0:ℝ) < s j := by exact_mod_cast hs j
    have h3 : (0:ℝ) < s (j + 1) := by exact_mod_cast hs (j + 1)
    have h4 : (3:ℝ) * s j ≤ 2 * s (j + 1) := by exact_mod_cast hg j
    have h5 : (3:ℝ) / s (j + 1) ≤ 2 / s j := by rw [div_le_div_iff₀ h3 h2]; linarith
    have h6 : ∑ i ∈ range d, (1:ℝ) / s (j + (i + 1)) = ∑ i ∈ range d, (1:ℝ) / s (j + 1 + i) :=
      sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by ring]
    rw [h6, add_zero]
    have : (3:ℝ) / s j = 2 / s j + 1 / s j := by ring
    linarith

/-- one number is charged at few scales -/
theorem charge_sum (s m : ℕ → ℕ) (hs : ∀ i, 0 < s i) (hg : ∀ i, 3 * s i ≤ 2 * s (i + 1)) (N A : ℕ)
    (hA : ∀ x, ((range N).filter fun i => s i ≤ x ∧ x ≤ 2 * m i).card ≤ A) (e : ℕ) :
    ∑ i ∈ (range N).filter (fun i => e ≤ m i), ((min e (s i) : ℕ) : ℝ) / s i ≤ A + 3 := by
  have hs' : ∀ i, (0:ℝ) < s i := fun i => by exact_mod_cast hs i
  rw [← sum_filter_add_sum_filter_not _ fun i => s i ≤ e]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ _i ∈ ((range N).filter fun i => e ≤ m i).filter fun i => s i ≤ e, (1:ℝ) :=
        sum_le_sum fun i _ => by
          rw [div_le_one (hs' i)]; exact_mod_cast Nat.min_le_right _ _
      _ = ((((range N).filter fun i => e ≤ m i).filter fun i => s i ≤ e).card : ℝ) := by simp
      _ ≤ A := by
        refine Nat.cast_le.2 ((card_le_card fun i hi => ?_).trans (hA e))
        obtain ⟨h1, h2⟩ := mem_filter.1 hi
        obtain ⟨h1, h3⟩ := mem_filter.1 h1
        exact mem_filter.2 ⟨h1, h2, by omega⟩
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    by_cases hex : ∃ i, e < s i
    swap
    · rw [sum_eq_zero fun i hi => absurd ⟨i, not_le.1 (mem_filter.1 hi).2⟩ hex]; norm_num
    set j := Nat.find hex with hj
    have hj1 : e < s j := Nat.find_spec hex
    have h1 : ∑ i ∈ ((range N).filter fun i => e ≤ m i).filter (fun i => ¬ s i ≤ e),
        ((min e (s i) : ℕ) : ℝ) / s i ≤ ∑ i ∈ range N, (e:ℝ) * (1 / s (j + i)) := by
      calc _ ≤ ∑ i ∈ ((range N).filter fun i => e ≤ m i).filter (fun i => ¬ s i ≤ e), (e:ℝ) * (1 / s i) :=
            sum_le_sum fun i _ => by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left _ _) (hs' i).le
        _ ≤ ∑ i ∈ (range N).image (fun i => j + i), (e:ℝ) * (1 / s i) := by
            refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.2 (hs' i).le)
            obtain ⟨a1, a2⟩ := mem_filter.1 hi
            have a3 := mem_range.1 (mem_filter.1 a1).1
            have a4 : j ≤ i := Nat.find_min' hex (not_le.1 a2)
            exact mem_image.2 ⟨i - j, mem_range.2 (by omega), by omega⟩
        _ = _ := sum_image fun a _ b _ h => by simpa using h
    refine h1.trans ?_
    rw [← mul_sum]
    have h2 := recip_sum s hs hg j N
    have h3 : (e:ℝ) ≤ s j := by exact_mod_cast hj1.le
    calc _ ≤ (e:ℝ) * (3 / s j) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ 3 := by rw [mul_div_assoc', div_le_iff₀ (hs' j)]; linarith

/-- marks and sinks of all scales -/
theorem side_sum (h : Closed V sp) (s m : ℕ → ℕ) (hs : ∀ i, 0 < s i) (hsm : ∀ i, s i ≤ m i)
    (hg : ∀ i, 3 * s i ≤ 2 * s (i + 1)) (N A : ℕ)
    (hA : ∀ x, ((range N).filter fun i => s i ≤ x ∧ x ≤ 2 * m i).card ≤ A) : ∃ c : ℕ → ℕ,
    ∑ i ∈ range N, ((mk V sp (s i) (m i) (c i) ∪ sinks V sp (m i)).card : ℝ) ≤ (2 * A + 3) * V.card := by
  choose c hc using fun i => good_phase h (hs i) (show 1 ≤ m i from (hs i).trans_le (hsm i))
  refine ⟨c, ?_⟩
  have hs' : ∀ i, (0:ℝ) < s i := fun i => by exact_mod_cast hs i
  have h1 : ∑ i ∈ range N, ((mk V sp (s i) (m i) (c i)).card : ℝ) ≤ (A + 3) * V.card := by
    calc _ ≤ ∑ i ∈ range N, ∑ w ∈ V.filter (fun w => (sp w).1.length ≤ m i),
          ((min (sp w).1.length (s i) : ℕ) : ℝ) / s i := by
          refine sum_le_sum fun i _ => ?_
          rw [← sum_div, le_div_iff₀ (hs' i)]
          exact_mod_cast hc i
      _ = ∑ w ∈ V, ∑ i ∈ (range N).filter (fun i => (sp w).1.length ≤ m i),
          ((min (sp w).1.length (s i) : ℕ) : ℝ) / s i := by
          simp only [sum_filter]; exact sum_comm
      _ ≤ ∑ w ∈ V, ((A:ℝ) + 3) := sum_le_sum fun w _ => charge_sum s m hs hg N A hA _
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ i ∈ range N, ((sinks V sp (m i)).card : ℝ) ≤ A * V.card := by
    have h3 : ∑ i ∈ range N, (sinks V sp (m i)).card ≤ ∑ w ∈ V, A := by
      calc _ ≤ ∑ i ∈ range N, (V.filter fun w => s i ≤ w.length ∧ w.length ≤ 2 * m i).card := by
            refine sum_le_sum fun i _ => card_le_card fun w hw => ?_
            obtain ⟨a1, a2, a3⟩ := mem_filter.1 hw
            have a4 := hsm i
            have a5 := (hs i).trans_le a4
            obtain ⟨l1, -, -⟩ := h.len a1 (by omega)
            unfold nx at a3
            split_ifs at a3 with b1 b2
            exact mem_filter.2 ⟨a1, by omega, by omega⟩
        _ = ∑ w ∈ V, ((range N).filter fun i => s i ≤ w.length ∧ w.length ≤ 2 * m i).card := by
            simp only [card_filter]; exact sum_comm
        _ ≤ _ := sum_le_sum fun w _ => hA _
    rw [sum_const, smul_eq_mul] at h3
    have : ((∑ i ∈ range N, (sinks V sp (m i)).card : ℕ) : ℝ) ≤ ((V.card * A : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this; linarith
  calc _ ≤ ∑ i ∈ range N, (((mk V sp (s i) (m i) (c i)).card : ℝ) + ((sinks V sp (m i)).card : ℝ)) :=
        sum_le_sum fun i _ => by exact_mod_cast card_union_le _ _
    _ ≤ _ := by rw [sum_add_distrib]; linarith

/-- Lemma 2.1 for a closed family -/
theorem closed_covers (h : Closed V sp) {T : List α} (hT : T ∈ V) (hV : ∀ w ∈ V, w <:+: T) (s m : ℕ → ℕ)
    (hs : ∀ i, 0 < s i) (hsm : ∀ i, s i ≤ m i) (hg : ∀ i, 3 * s i ≤ 2 * s (i + 1)) (N A : ℕ)
    (hA : ∀ x, ((range N).filter fun i => s i ≤ x ∧ x ≤ 2 * m i).card ≤ A) :
    ∃ I : ℕ → Finset (List α), (∀ i, Covers T (s i) (m i) (I i)) ∧
      ∑ i ∈ range N, ((I i).card : ℝ) ≤ (5 * A + 6) * V.card := by
  obtain ⟨c, hc⟩ := side_sum h s m hs hsm hg N A hA
  obtain ⟨c', hc'⟩ := side_sum h.rev s m hs hsm hg N A hA
  refine ⟨fun i => GI V sp (s i) (m i) (c i) (c' i), fun i =>
    gi_covers h hT hV (hs i) ((hs i).trans_le (hsm i)) _ _, ?_⟩
  have hr : ((V.image List.reverse).card : ℝ) ≤ V.card := by exact_mod_cast card_image_le
  have h2 : ∑ i ∈ range N, ((V.filter fun w => s i ≤ w.length ∧ w.length ≤ m i).card : ℝ) ≤ A * V.card := by
    have h3 : ∑ i ∈ range N, (V.filter fun w => s i ≤ w.length ∧ w.length ≤ m i).card ≤ ∑ w ∈ V, A := by
      calc _ = ∑ w ∈ V, ((range N).filter fun i => s i ≤ w.length ∧ w.length ≤ m i).card := by
            simp only [card_filter]; exact sum_comm
        _ ≤ _ := sum_le_sum fun w _ => (card_le_card fun i hi => by
            obtain ⟨a1, a2, a3⟩ := mem_filter.1 hi
            exact mem_filter.2 ⟨a1, a2, by omega⟩).trans (hA w.length)
    rw [sum_const, smul_eq_mul] at h3
    have : ((∑ i ∈ range N, (V.filter fun w => s i ≤ w.length ∧ w.length ≤ m i).card : ℕ) : ℝ) ≤
      ((V.card * A : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this; linarith
  have h4 : ((2:ℝ) * A + 3) * (V.image List.reverse).card ≤ (2 * A + 3) * V.card :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  calc _ ≤ ∑ i ∈ range N, (((V.filter fun w => s i ≤ w.length ∧ w.length ≤ m i).card : ℝ) +
        (((mk V sp (s i) (m i) (c i) ∪ sinks V sp (m i)).card : ℝ) +
        ((mk (V.image List.reverse) (rsp sp) (s i) (m i) (c' i) ∪ sinks (V.image List.reverse) (rsp sp) (m i)).card : ℝ))) :=
        sum_le_sum fun i _ => by
          have : (GI V sp (s i) (m i) (c i) (c' i)).card ≤ (V.filter fun w => s i ≤ w.length ∧ w.length ≤ m i).card +
              ((mk V sp (s i) (m i) (c i) ∪ sinks V sp (m i)).card +
              (mk (V.image List.reverse) (rsp sp) (s i) (m i) (c' i) ∪ sinks (V.image List.reverse) (rsp sp) (m i)).card) :=
            (card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
              (Nat.add_le_add card_image_le (card_image_le.trans card_image_le))) _)
          exact_mod_cast this
    _ ≤ _ := by rw [sum_add_distrib, sum_add_distrib]; linarith

end Grammar
