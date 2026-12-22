import Grammar.Geo
import Grammar.Measures

/-! # Lemma 2.2: few intervals contain an occurrence of every short substring -/

open Classical Finset

namespace Grammar

variable {α : Type} {T : List α}

theorem cover (h0 : T ≠ []) {m : ℕ} (hm : 0 < m) : ∃ I : Finset ℕ,
    (I.card : ℝ) ≤ 6 * delta T ∧ (I.card : ℝ) ≤ 1 + T.length / m ∧
    ∀ p k, k ≤ m → p + k ≤ T.length →
      ∃ a ∈ I, ∃ i, i + k ≤ 2 * m ∧ a + i + k ≤ T.length ∧ sub T (a + i) k = sub T p k := by
  have hd := one_delta h0
  by_cases hn : T.length < m
  · refine ⟨{0}, by simp; linarith, by simp; positivity, fun p k hk hp => ⟨0, by simp, p, by omega, by omega, ?_⟩⟩
    simp
  rw [not_lt] at hn
  let J : Finset ℕ := (range (T.length / m)).filter fun j => ∃ b, FirstAt T b m ∧ b / m = j
  have hq : T.length / m * m ≤ T.length := Nat.div_mul_le_self _ _
  have inj : Set.InjOn (fun j => j * m) (J : Set ℕ) := fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hm h
  refine ⟨J.image fun j => j * m, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn inj]
    set J' := J.filter fun j => 1 ≤ j ∧ (j + 3) * m ≤ T.length with hJ'
    have h1 : J.card ≤ J'.card + 3 := by
      have : J ⊆ J' ∪ {0, T.length / m - 1, T.length / m - 2} := by
        intro j hj
        by_cases h : 1 ≤ j ∧ (j + 3) * m ≤ T.length
        · exact mem_union_left _ (mem_filter.2 ⟨hj, h⟩)
        · refine mem_union_right _ ?_
          have hj1 := mem_range.1 (mem_filter.1 hj).1
          by_cases h2 : 1 ≤ j
          · have h3 : ¬ (j + 3) ≤ T.length / m := fun h3 =>
              h ⟨h2, (Nat.mul_le_mul_right m h3).trans hq⟩
            have : j = T.length / m - 1 ∨ j = T.length / m - 2 := by omega
            simp only [mem_insert, mem_singleton]; tauto
          · simp only [mem_insert, mem_singleton]; omega
      exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_le_three _))
    have h2 : J'.card * m ≤ distinct T (3 * m) := by
      let S := (J' ×ˢ range m).image fun x => (x.1 - 1) * m + x.2
      have hS : S.card = J'.card * m := by
        rw [card_image_of_injOn, card_product, card_range]
        rintro ⟨j, i⟩ h ⟨j', i'⟩ h' e
        have a1 := (mem_filter.1 (mem_product.1 (mem_coe.1 h)).1).2.1
        have a2 := mem_range.1 (mem_product.1 (mem_coe.1 h)).2
        have b1 := (mem_filter.1 (mem_product.1 (mem_coe.1 h')).1).2.1
        have b2 := mem_range.1 (mem_product.1 (mem_coe.1 h')).2
        simp only at e a1 a2 b1 b2
        have e1 := congrArg (· / m) e
        have e2 := congrArg (· % m) e
        simp only [mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt a2, Nat.div_eq_of_lt b2] at e1
        simp only [mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt b2] at e2
        ext <;> simp <;> omega
      rw [← hS]
      refine first_count (by omega) fun x hx => ?_
      obtain ⟨⟨j, i⟩, h, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2⟩ := mem_product.1 h
      obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
      obtain ⟨b, hb, rfl⟩ := (mem_filter.1 h3).2
      have h2 := mem_range.1 h2
      simp only at h2 h4 h5 ⊢
      obtain ⟨j, hj⟩ : ∃ j, b / m = j + 1 := ⟨b / m - 1, by omega⟩
      rw [hj] at h5 ⊢
      have c1 := Nat.div_add_mod b m
      have c2 := Nat.mod_lt b hm
      rw [hj] at c1
      have c3 : m * (j + 1) = j * m + m := by ring
      have c4 : (j + 1 + 3) * m = j * m + 4 * m := by ring
      rw [Nat.add_sub_cancel]
      exact hb.extend (by omega) (by omega) (by omega)
    have h3 := distinct_delta T (k := 3 * m) (by omega)
    have h4 : (J'.card : ℝ) * m ≤ delta T * ((3 * m : ℕ) : ℝ) := le_trans (by exact_mod_cast h2) h3
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have h5 : (J'.card : ℝ) ≤ 3 * delta T := by
      push_cast at h4
      nlinarith
    have h6 : (J.card : ℝ) ≤ J'.card + 3 := by exact_mod_cast h1
    linarith
  · have h1 : (J.image fun j => j * m).card ≤ T.length / m :=
      card_image_le.trans ((card_filter_le _ _).trans (by simp))
    have h2 : ((T.length / m : ℕ) : ℝ) ≤ T.length / m := Nat.cast_div_le
    have h3 := (Nat.cast_le (α := ℝ)).2 h1
    linarith
  · intro p k hk hp
    set a := min p (T.length - m) with ha
    have hm2 := sub_length (T := T) (a := a) (k := m) (by omega)
    obtain ⟨b, hb, he⟩ := exists_first (sub_infix T a m)
    rw [hm2] at hb he
    have hb1 := hb.1
    have hbm : b / m < T.length / m := by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hm]
      have := Nat.div_mul_le_self b m
      have e : (b / m + 1) * m = b / m * m + m := by ring
      omega
    refine ⟨b / m * m, mem_image.2 ⟨_, mem_filter.2 ⟨mem_range.2 hbm, b, hb, rfl⟩, rfl⟩,
      b % m + (p - a), ?_, ?_, ?_⟩
    · have := Nat.mod_lt b hm; omega
    · have := Nat.div_add_mod b m; rw [mul_comm] at this; omega
    · have e1 := Nat.div_add_mod b m
      rw [mul_comm] at e1
      rw [show b / m * m + (b % m + (p - a)) = b + (p - a) by omega,
        ← sub_sub T (a := b) (k := m) (by omega), he, sub_sub T (by omega)]
      congr 1; omega

/-- `γ ≤ C δ ℓ(δ)` -/
theorem gamma_le_delta (h0 : T ≠ []) :
    (gamma T : ℝ) ≤ 240 * (delta T * ell T.length (delta T)) := by
  have hd := one_delta h0
  have hn : 0 < T.length := List.length_pos_iff.2 h0
  choose I h1 h2 h3 using fun i : ℕ => cover (T := T) h0 (m := 2 ^ (i + 1)) (by positivity)
  let N := Nat.log 2 T.length + 1
  let Γ : Finset ℕ := (range N).biUnion fun i => (I i ×ˢ range 4).image fun x => x.1 + x.2 * 2 ^ i
  have hΓ : IsAttractor T Γ := by
    intro w hw hi
    have hl := List.length_pos_iff.2 hw
    set i := Nat.log 2 w.length with hid
    have l1 : 2 ^ i ≤ w.length := Nat.pow_log_le_self 2 hl.ne'
    have l2 : w.length < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    obtain ⟨p, hp, he⟩ := infix_pos hi
    obtain ⟨a, ha, k, k1, k2, k3⟩ := h3 i p w.length l2.le hp
    refine ⟨a + k, k3.trans he, a + (k + w.length - 1) / 2 ^ i * 2 ^ i, ?_, ?_, ?_⟩
    · refine mem_biUnion.2 ⟨i, mem_range.2 ?_, mem_image.2 ⟨(a, (k + w.length - 1) / 2 ^ i), mem_product.2 ⟨ha, mem_range.2 ?_⟩, rfl⟩⟩
      · have := Nat.log_mono_right (b := 2) hi.length_le; omega
      · rw [Nat.div_lt_iff_lt_mul (by positivity)]
        rw [pow_succ] at k1; omega
    · have := Nat.div_add_mod (k + w.length - 1) (2 ^ i)
      have := Nat.mod_lt (k + w.length - 1) (show 0 < 2 ^ i by positivity)
      have e : (k + w.length - 1) / 2 ^ i * 2 ^ i = 2 ^ i * ((k + w.length - 1) / 2 ^ i) := mul_comm _ _
      omega
    · have := Nat.div_mul_le_self (k + w.length - 1) (2 ^ i); omega
  have c1 : gamma T ≤ ∑ i ∈ range N, (I i).card * 4 := by
    refine (gamma_le hΓ).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
    exact card_image_le.trans (by rw [card_product, card_range])
  have c2 := (Nat.cast_le (α := ℝ)).2 c1
  push_cast at c2
  have hdn := delta_length T
  have c3 : ∀ i ∈ range N, ((I i).card : ℝ) * 4 ≤ 24 * min (delta T) (T.length / 2 ^ i) := by
    intro i hi
    have l1 : (2:ℝ) ^ i ≤ T.length := by
      have := Nat.pow_le_of_le_log hn.ne' (show i ≤ Nat.log 2 T.length by have := mem_range.1 hi; omega)
      exact_mod_cast this
    have l2 : (1:ℝ) ≤ T.length / 2 ^ i := (one_le_div (by positivity)).2 l1
    have l3 := h2 i
    push_cast at l3
    have l4 : (T.length:ℝ) / 2 ^ (i + 1) = T.length / 2 ^ i / 2 := by rw [pow_succ]; field_simp
    rw [l4] at l3
    rcases min_choice (delta T) (T.length / 2 ^ i) with h | h <;> rw [h]
    · linarith [h1 i]
    · linarith
  have c4 := geo (g := delta T) (β := 2) (y := T.length) (by linarith) (by norm_num) hdn N
  have c5 := c2.trans (sum_le_sum c3)
  rw [← mul_sum] at c5
  have hl0 : 0 ≤ Real.log (T.length / delta T) := Real.log_nonneg ((one_le_div (by linarith)).2 hdn)
  have hl2 : (1:ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have c6 : Real.log (T.length / delta T) / Real.log 2 ≤ 2 * Real.log (T.length / delta T) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold ell
  have c7 : delta T * (4 + Real.log (T.length / delta T) / Real.log 2) ≤
      delta T * (4 + 2 * Real.log (T.length / delta T)) := by gcongr
  nlinarith [mul_nonneg (show (0:ℝ) ≤ delta T by linarith) hl0]

end Grammar
