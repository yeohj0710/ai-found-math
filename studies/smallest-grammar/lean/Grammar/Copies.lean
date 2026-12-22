import Grammar.Level

/-! # `d` copies over disjoint alphabets, and the lower bound for their grammars -/

open Classical Finset

namespace Grammar.Low

variable {r : ℕ} (D : Two r)

/-- the letters of copy `j` -/
def lt (j : ℕ) (c : Bool) : ℕ := 2 * j + if c then 1 else 0

theorem lt_div (j : ℕ) (c : Bool) : lt j c / 2 = j := by unfold lt; split_ifs <;> omega

theorem lt_inj (j : ℕ) : Function.Injective (lt j) := by
  intro c c' h; cases c <;> cases c' <;> simp [lt] at h ⊢

/-- letter `o` of the string -/
noncomputable def zf (H d : ℕ) (o : ℕ) : ℕ :=
  if o < d * Mm r ^ H then lt (o / Mm r ^ H) (D.E H false (o % Mm r ^ H)) else 2 * d

noncomputable def Zs (H d n : ℕ) : List ℕ := (List.range n).map (zf D H d)

variable {D}

theorem zf_copy {H d j o : ℕ} (hj : j < d) (ho : o < Mm r ^ H) :
    zf D H d (j * Mm r ^ H + o) = lt j (D.E H false o) := by
  have hp : 0 < Mm r ^ H := pow_pos Mm_pos _
  have h1 : (j + 1) * Mm r ^ H ≤ d * Mm r ^ H := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h1
  rw [zf, if_pos (by omega), mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt ho, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ho, add_zero]

theorem range_infix {β : Type} (f : ℕ → β) {a b n : ℕ} (h : a + b ≤ n) :
    (List.range b).map (fun o => f (a + o)) <:+: (List.range n).map f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(List.range a).map f, (List.range c).map fun o => f (a + b + o), ?_⟩
  rw [List.range_add, List.range_add]
  simp [Function.comp_def]

theorem copy_infix {H d n j : ℕ} (hj : j < d) (hn : d * Mm r ^ H ≤ n) :
    ((List.range (Mm r ^ H)).map fun o => lt j (D.E H false o)) <:+: Zs D H d n := by
  have h1 : (j + 1) * Mm r ^ H ≤ d * Mm r ^ H := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h1
  have := range_infix (zf D H d) (a := j * Mm r ^ H) (b := Mm r ^ H) (h1.trans hn)
  have e : (List.range (Mm r ^ H)).map (fun o => lt j (D.E H false o)) =
      (List.range (Mm r ^ H)).map fun o => zf D H d (j * Mm r ^ H + o) :=
    List.map_congr_left fun o ho => (zf_copy hj (List.mem_range.1 ho)).symm
  rw [e]; exact this

theorem rcost_total {ι α : Type} (A : Finset ι) {G : Gram α} (P : ι → List α → Prop)
    (f : ι → List α → ℝ) (C : ℝ) (h : ∀ e, ∑ x ∈ A, phi G (P x) (f x) e ≤ C) :
    ∑ x ∈ A, rcost G (P x) (f x) G ≤ C * size G := by
  have h1 : ∀ r : List (α ⊕ ℕ), ∑ x ∈ A, (r.map (phi G (P x) (f x))).sum ≤ C * r.length := by
    intro r
    induction r with
    | nil => simp
    | cons e r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, sum_add_distrib]
      push_cast; linarith [h e]
  have h2 : ∀ L : Gram α, ∑ x ∈ A, rcost G (P x) (f x) L ≤ C * size L := by
    intro L
    induction L with
    | nil => simp [rcost, size]
    | cons r L ih =>
      have e : ∀ x, rcost G (P x) (f x) (r :: L) =
          (r.map (phi G (P x) (f x))).sum + rcost G (P x) (f x) L := fun x => by simp [rcost]
      simp only [e, sum_add_distrib, size_cons]
      push_cast; linarith [h1 r]
  exact h2 G

/-- one string pays only a constant over all levels -/
theorem level_sum {α : Type} (hM : 2 ≤ Mm r) (q : List α) (H : ℕ) :
    ∑ i ∈ range H, (if q.length ≤ Mm r ^ (i + 1) then fp (Mm r ^ i) q else 0) ≤ 8 := by
  by_cases hq : q.length = 0
  · refine (sum_nonpos fun i _ => ?_).trans (by norm_num)
    simp [fp, hq]
  set k := Nat.log (Mm r) q.length
  have h1 : q.length < Mm r ^ (k + 1) := Nat.lt_pow_succ_log_self hM _
  have hM' : (2:ℝ) ≤ Mm r := by exact_mod_cast hM
  have key : ∀ i ∈ range H, (if q.length ≤ Mm r ^ (i + 1) then fp (Mm r ^ i) q else 0) ≤
      (if i + 1 = k then 3 else 0) + (if i = k then 3 else 0) +
        (if k < i then ((1:ℝ) / 2) ^ (i - (k + 1)) else 0) := by
    intro i _
    have h3 : fp (Mm r ^ i) q ≤ 3 := min_le_left _ _
    by_cases h2 : q.length ≤ Mm r ^ (i + 1)
    swap
    · rw [if_neg h2]; split_ifs <;> positivity
    rw [if_pos h2]
    rcases lt_trichotomy i k with h | h | h
    · have : i + 1 = k := by
        by_contra hne
        have h4 := Nat.pow_log_le_self (Mm r) hq
        have h5 : Mm r ^ (i + 1) < Mm r ^ k := Nat.pow_lt_pow_right hM (by omega)
        exact absurd (h4.trans h2) (not_le.2 h5)
      rw [if_pos this, if_neg h.ne, if_neg (by omega)]; linarith
    · rw [if_neg (by omega), if_pos h, if_neg (by omega)]; linarith
    · rw [if_neg (by omega), if_neg h.ne', if_pos h]
      refine (min_le_right _ _).trans ?_
      have h4 : (q.length:ℝ) ≤ (Mm r:ℝ) ^ (k + 1) := by exact_mod_cast h1.le
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ i from h)
      rw [Nat.add_sub_cancel_left]
      push_cast
      rw [div_le_iff₀ (by positivity), pow_add, mul_comm ((Mm r:ℝ) ^ (k + 1)), ← mul_assoc]
      have h5 : 1 ≤ ((1:ℝ) / 2) ^ m * (Mm r:ℝ) ^ m := by
        rw [← mul_pow]; exact one_le_pow₀ (by linarith)
      nlinarith [show (0:ℝ) < (Mm r:ℝ) ^ (k + 1) by positivity]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have a1 : ∑ i ∈ range H, (if i + 1 = k then (3:ℝ) else 0) ≤ 3 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : ((range H).filter fun i => i + 1 = k).card ≤ 1 := card_le_one.2 fun a ha b hb => by
      have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; omega
    have : (((range H).filter fun i => i + 1 = k).card : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  have a2 : ∑ i ∈ range H, (if i = k then (3:ℝ) else 0) ≤ 3 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  have a3 : ∑ i ∈ range H, (if k < i then ((1:ℝ) / 2) ^ (i - (k + 1)) else 0) ≤ 2 := by
    rw [← sum_filter]
    rw [← sum_image (s := (range H).filter fun i => k < i) (g := fun i => i - (k + 1))
      (f := fun m => ((1:ℝ) / 2) ^ m)]
    · refine (sum_le_sum_of_subset_of_nonneg (t := range H) (fun m hm => ?_)
        fun _ _ _ => by positivity).trans (sum_geometric_two_le H)
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
      have := mem_range.1 (mem_filter.1 hi).1
      exact mem_range.2 (by omega)
    · intro a ha b hb h
      have := (mem_filter.1 (mem_coe.1 ha)).2; have := (mem_filter.1 (mem_coe.1 hb)).2
      simp only at h; omega
  linarith

/-- the lower bound for grammars -/
theorem low_size {H d n : ℕ} (hn : d * Mm r ^ H ≤ n) (h0 : Zs D H d n ≠ []) :
    (d * H : ℝ) * smallest (str r (D.X false)) ≤ 32 * smallest (Zs D H d n) := by
  obtain ⟨G, hG, hs⟩ := smallest_spec _ h0
  have hM := Mm_big D
  have h1 := rcost_total (G := G) (range d ×ˢ range H) (fun x => Gd D (lt x.1) H x.2)
    (fun x => fp (Mm r ^ x.2)) 8 (by
      intro e
      rw [sum_product]
      set q := symbol (values G) e
      have key : ∀ j ∈ range d, ∑ i ∈ range H, phi G (Gd D (lt j) H i) (fp (Mm r ^ i)) e ≤
          if j = (q.headD 0) / 2 then 8 else 0 := by
        intro j _
        split_ifs with hj
        · refine le_trans (sum_le_sum fun i _ => ?_) (level_sum (r := r) (by omega) q H)
          unfold phi
          split_ifs with a1 a2
          · exact le_rfl
          · exact absurd a1.2 a2
          · exact fp_nonneg _ _
          · exact le_rfl
        · refine sum_nonpos fun i _ => ?_
          unfold phi
          split_ifs with a1
          · obtain ⟨⟨s, b1, b2⟩, -⟩ := a1
            rcases hq : q with _ | ⟨a, q'⟩
            · have : symbol (values G) e = [] := hq
              rw [this]; simp [fp]
            · exfalso; apply hj
              have h2 := b2 0 (by rw [show symbol (values G) e = a :: q' from hq]; simp)
              rw [show symbol (values G) e = a :: q' from hq] at h2
              simp at h2
              rw [hq, List.headD_cons, h2, lt_div]
          · exact le_rfl
      refine (sum_le_sum key).trans ?_
      rw [sum_ite_eq']; split_ifs <;> norm_num)
  have h2 : ∑ _x ∈ range d ×ˢ range H, (smallest (str r (D.X false)) : ℝ) ≤
      ∑ x ∈ range d ×ˢ range H, 4 * rcost G (Gd D (lt x.1) H x.2) (fp (Mm r ^ x.2)) G := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨x1, x2⟩ := mem_product.1 hx
    exact level (lt_inj x.1) hG.1 hG.2 (mem_range.1 x2) (copy_infix (mem_range.1 x1) hn)
  rw [← mul_sum, sum_const, card_product, card_range, card_range, nsmul_eq_mul] at h2
  rw [← hs]
  push_cast at h2
  linarith

end Grammar.Low
