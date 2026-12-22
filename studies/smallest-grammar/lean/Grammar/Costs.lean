import Grammar.Step

/-! # The total cost of the coarse words -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

theorem tidy {k f g p w : ℕ} (h : k ≤ f * 2 ^ 32 + g + 7 * p) (h1 : f ≤ w) (h2 : p ≤ w) :
    k ≤ 2 ^ 33 * w + g := by omega

theorem kap_sum (hD : Scaled D) {b V K : ℕ} {B : ℝ} {I : ℕ → Finset ℕ} {m : ℕ → ℕ} (hb : 0 < b)
    (hB : B = ((3:ℝ) / 2) ^ b) (G : ℕ → ℝ)
    (hG : ∀ j, j < b * V → ∑ k ∈ (Icc 2 D.n).filter (fun k : ℕ => B < k),
      (k * B) * ((Grp D (2 * j + 1) k).ncard : ℝ) ≤ G j) :
    ((∑ v ∈ range V, ∑ w ∈ (bw_finite hD (2 * (b * (v + 1)))).toFinset,
      kap D b B K V I m (v, w) : ℕ) : ℝ) ≤
      2 ^ 33 * ∑ v ∈ range (V + 1), ((Wset D (2 * (b * v)) 1).ncard : ℝ) +
        26 * ∑ j ∈ range (b * V), G j := by
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ (by norm_num)
  let F : Finset (ℕ × List α) := (range V).biUnion fun v =>
    (bw_finite hD (2 * (b * (v + 1)))).toFinset.image fun w => (v, w)
  have hF : ∀ a, a ∈ F ↔ a.1 ∈ range V ∧ a.2 ∈ (bw_finite hD (2 * (b * (a.1 + 1)))).toFinset := by
    rintro ⟨v, w⟩
    simp only [F, mem_biUnion, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨v', h1, w', h2, rfl, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨v, h1, w, h2, rfl, rfl⟩
  rw [← sum_finset_product F (range V) (fun v => (bw_finite hD (2 * (b * (v + 1)))).toFinset) hF
    (f := fun a => kap D b B K V I m a)]
  let Pg : ℕ × List α → Prop := fun a => ∃ y : ℕ × ℕ × List (α × ℕ), GrpW D b a.1 B y.1 y.2.1 y.2.2 a.2
  let Pr : ℕ × List α → Prop := fun a =>
    ∃ y : ℤ × ℕ, ∃ j k X, RunW D b a.1 B K V y.1 y.2 j k X a.2
  let Y : ℕ × List α → ℕ × ℕ × List (α × ℕ) := fun a => if h : Pg a then h.choose else (0, 0, [])
  let Z : ℕ × List α → ℤ × ℕ := fun a => if h : Pr a then h.choose else (0, 0)
  have hY : ∀ a, Pg a → GrpW D b a.1 B (Y a).1 (Y a).2.1 (Y a).2.2 a.2 := fun a h => by
    simp only [Y, dif_pos h]; exact h.choose_spec
  have hZ : ∀ a, Pr a → ∃ j k X, RunW D b a.1 B K V (Z a).1 (Z a).2 j k X a.2 := fun a h => by
    simp only [Z, dif_pos h]; exact h.choose_spec
  have hk : ∀ a, kap D b B K V I m a ≤ 2 ^ 32 +
      (if Pg a then ⌈25 * ((Y a).2.1 : ℝ) * B⌉₊ else 0) +
      (if Pr a then 7 * ((range (V + 1)).filter fun v' => a.1 + 1 ≤ v' ∧ B ^ v' ≤ ((Z a).2 : ℝ)).card
        else 0) := by
    intro a
    unfold kap
    split_ifs with c1 c2 c3 c3 c2 c3 c3 <;> first | omega | skip
    all_goals first
      | (simp only [Y, dif_pos (show Pg a from c2)]; omega)
      | (simp only [Z, dif_pos (show Pr a from c3)]; omega)
      | (exact absurd (by assumption) (by assumption))
  have h1 := sum_le_sum fun a (_ : a ∈ F) => hk a
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, smul_eq_mul,
    ← mul_sum] at h1
  -- number of words
  have n1 : F.card ≤ ∑ v ∈ range (V + 1), (Wset D (2 * (b * v)) 1).ncard := by
    rw [sum_range_succ']
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le.trans ?_)
    rw [← Set.ncard_eq_toFinset_card _ (bw_finite hD _)]
    exact bw_card hD _
  -- groups
  have n2 : ((∑ a ∈ F.filter Pg, ⌈25 * ((Y a).2.1 : ℝ) * B⌉₊ : ℕ) : ℝ) ≤ 26 * ∑ j ∈ range (b * V), G j := by
    have finG : ∀ j k, (Grp D (2 * j + 1) k).Finite := fun j k =>
      (windows_len hD (2 * j + 1) k).1.subset (by rintro w ⟨x, l, -, h2, h3⟩; exact ⟨x, l, h2, h3⟩)
    let E : Finset (ℕ × ℕ × List (α × ℕ)) := (range (b * V)).biUnion fun j =>
      ((Icc 2 D.n).filter fun k : ℕ => B < k).biUnion fun k =>
        (finG j k).toFinset.image fun L => (j, k, L)
    have e1 : ∑ j ∈ range (b * V), ∑ k ∈ (Icc 2 D.n).filter (fun k : ℕ => B < k),
        26 * ((k * B) * ((Grp D (2 * j + 1) k).ncard : ℝ)) = ∑ y ∈ E, 26 * ((y.2.1 : ℝ) * B) := by
      rw [sum_biUnion]
      · refine sum_congr rfl fun j _ => ?_
        rw [sum_biUnion]
        · refine sum_congr rfl fun k _ => ?_
          rw [sum_image (by intro L _ L' _ h; simpa using h)]
          simp only [sum_const, nsmul_eq_mul]
          rw [Set.ncard_eq_toFinset_card _ (finG j k)]; ring
        · intro k _ k' _ hne
          refine disjoint_left.2 fun y h h' => hne ?_
          obtain ⟨L, -, rfl⟩ := mem_image.1 h
          obtain ⟨L', -, h2⟩ := mem_image.1 h'
          simp only [Prod.mk.injEq] at h2; exact h2.2.1.symm
      · intro j _ j' _ hne
        refine disjoint_left.2 fun y h h' => hne ?_
        obtain ⟨k, -, h1⟩ := mem_biUnion.1 h
        obtain ⟨L, -, rfl⟩ := mem_image.1 h1
        obtain ⟨k', -, h1'⟩ := mem_biUnion.1 h'
        obtain ⟨L', -, h2⟩ := mem_image.1 h1'
        simp only [Prod.mk.injEq] at h2; exact h2.1.symm
    have e2 : ∑ a ∈ F.filter Pg, 26 * (((Y a).2.1 : ℝ) * B) ≤ ∑ y ∈ E, 26 * ((y.2.1 : ℝ) * B) := by
      rw [← sum_image (s := F.filter Pg) (g := Y) (f := fun y => 26 * ((y.2.1 : ℝ) * B))]
      · refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => by positivity
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
        obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
        obtain ⟨r1, r2, r3, r4, r5, -⟩ := hY a ha2
        have hav := mem_range.1 ((hF a).1 ha1).1
        have hj : (Y a).1 < b * V := by
          have e1 := Nat.lt_mul_div_succ (Y a).1 hb
          rw [r1] at e1
          exact e1.trans_le (Nat.mul_le_mul_left _ hav)
        exact mem_biUnion.2 ⟨(Y a).1, mem_range.2 hj, mem_biUnion.2 ⟨(Y a).2.1,
          mem_filter.2 ⟨mem_Icc.2 ⟨r3, r4⟩, r2⟩, mem_image.2 ⟨(Y a).2.2,
            (Set.Finite.mem_toFinset _).2 r5, rfl⟩⟩⟩
      · intro a ha a' ha' h
        obtain ⟨r1, -, -, -, -, r6, -⟩ := hY a (mem_filter.1 ha).2
        obtain ⟨s1, -, -, -, -, s6, -⟩ := hY a' (mem_filter.1 ha').2
        exact Prod.ext (by rw [← r1, ← s1, h]) (by rw [← r6, ← s6, h])
    push_cast
    calc _ ≤ ∑ a ∈ F.filter Pg, 26 * (((Y a).2.1 : ℝ) * B) := by
          refine sum_le_sum fun a ha => ?_
          have r2 := (hY a (mem_filter.1 ha).2).2.1
          have h2 := (Nat.ceil_lt_add_one (show 0 ≤ 25 * ((Y a).2.1 : ℝ) * B by positivity)).le
          have : 1 ≤ ((Y a).2.1 : ℝ) * B := by nlinarith
          linarith
      _ ≤ _ := e2
      _ = _ := e1.symm
      _ = 26 * ∑ j ∈ range (b * V), ∑ k ∈ (Icc 2 D.n).filter (fun k : ℕ => B < k),
        ((k * B) * ((Grp D (2 * j + 1) k).ncard : ℝ)) := by simp only [mul_sum]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => hG j (mem_range.1 hj)) (by norm_num)
  -- runs
  have n3 := charge (K := K) (V := V) hD hB (F.filter Pr) (fun a => (Z a).1) (fun a => (Z a).2)
    (fun a ha => hZ a (mem_filter.1 ha).2)
  have h1' : ∑ a ∈ F, kap D b B K V I m a ≤ F.card * 2 ^ 32 +
      ∑ a ∈ F.filter Pg, ⌈25 * ((Y a).2.1 : ℝ) * B⌉₊ + 7 * ∑ a ∈ F.filter Pr,
        ((range (V + 1)).filter fun v' => a.1 + 1 ≤ v' ∧ B ^ v' ≤ ((Z a).2 : ℝ)).card := by
    convert h1
  have h2 : ∑ a ∈ F, kap D b B K V I m a ≤
      2 ^ 33 * (∑ v ∈ range (V + 1), (Wset D (2 * (b * v)) 1).ncard) +
        ∑ a ∈ F.filter Pg, ⌈25 * ((Y a).2.1 : ℝ) * B⌉₊ := (tidy h1' n1 n3)
  have h3 := (Nat.cast_le (α := ℝ)).2 h2
  push_cast at h3 n2 ⊢
  linarith

end Grammar.Parts
