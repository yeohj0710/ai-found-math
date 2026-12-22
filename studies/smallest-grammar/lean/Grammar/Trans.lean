import Grammar.Exponents

/-! # One transition: the three kinds of coarse blocks -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

/-- a long block is not changed -/
theorem stay {q : ℕ} {x : ℤ} {l : ℕ} (h : Blk (H D q) q x l) (d : ℕ)
    (hd : ∀ i, i < d → D.u ((q + i) / 2) < l) : Blk (H D (q + d)) (q + d) x l := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have h1 := ih fun i hi => hd i (by omega)
    have h2 : D.u ((q + d) / 2) < l := hd d (by omega)
    refine ⟨h.1, cut_succ.2 ⟨h1.2.1, fun hr => ?_⟩, cut_succ.2 ⟨h1.2.2.1, fun hr => ?_⟩,
      fun i i1 i2 i3 => h1.2.2.2 i i1 i2 (Cut.of_succ i3)⟩
    · obtain ⟨l1, l2, -, a2⟩ := rem_act hr
      have := a2.1.unique h1
      have : l2 ≤ D.u ((q + d) / 2) := a2.2.1
      omega
    · obtain ⟨l1, l2, a1, -⟩ := rem_act hr
      have e : x + (l:ℤ) - l = x := by ring
      have := a1.1.unique_left (l' := l) (by rw [e]; exact h1)
      have : l1 ≤ D.u ((q + d) / 2) := a1.2.1
      omega

/-- the cheap coarse words -/
def Cheap (D : Data α) (b v : ℕ) (I : Finset ℕ) (m : ℕ) (w : List α) : Prop :=
  Made (BW D (2 * (b * v)) ∪ Listed D (2 * (b * v)) I (2 * m)) (2 ^ 32) w

/-- the words of long groups -/
def GrpW (D : Data α) (b v : ℕ) (B : ℝ) (j k : ℕ) (L : List (α × ℕ)) (w : List α) : Prop :=
  j / b = v ∧ B < k ∧ 2 ≤ k ∧ k ≤ D.n ∧ L ∈ Grp D (2 * j + 1) k ∧ L.map Prod.fst = w ∧
    Made (BW D (2 * (b * v))) ⌈25 * k * B⌉₊ w

/-- the words of long runs -/
def RunW (D : Data α) (b v : ℕ) (B : ℝ) (K V : ℕ) (x : ℤ) (l : ℕ) (j k : ℕ) (X : List (α × ℕ))
    (w : List α) : Prop :=
  Blk (H D (2 * (b * (v + 1)))) (2 * (b * (v + 1))) x l ∧ 0 ≤ x ∧ x + l ≤ D.n ∧
    Inner D (2 * (b * v)) x l ∧ wd D x l = w ∧ j / b = v ∧ Run D j X k ∧ 2 ^ 14 ≤ k ∧
    w = pw (X.map Prod.fst) k ∧
    Nat.log K k + 1 ≤ 7 * ((range (V + 1)).filter fun v' => v + 1 ≤ v' ∧ B ^ v' ≤ l).card

theorem coarse (hD : Scaled D) {T : List α} (hT : Text D T) {b v m V : ℕ} {B : ℝ} {K : ℕ}
    {I : Finset ℕ} (hb : 2 ≤ b) (hB : B = ((3:ℝ) / 2) ^ b) (hK : B ≤ K)
    (hI : ∀ p k, k ≤ m → p + k ≤ T.length →
      ∃ a ∈ I, ∃ i, i + k ≤ 2 * m ∧ a + i + k ≤ T.length ∧ sub T (a + i) k = sub T p k)
    (hm : B ^ 2 * B ^ v ≤ m) (hV : ∀ v', B ^ v' ≤ D.n → v' ≤ V)
    {w : List α} (hw : w ∈ BW D (2 * (b * (v + 1)))) :
    Cheap D b v I m w ∨ (∃ j k L, GrpW D b v B j k L w) ∨ ∃ x l j k X, RunW D b v B K V x l j k X w := by
  obtain ⟨x, l, hbl, h0, hn, rfl⟩ := hw
  have hB94 : 9 / 4 ≤ B := by
    rw [hB]
    calc (9/4:ℝ) = (3/2) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb
  have hs : (1:ℝ) ≤ B ^ v := one_le_pow₀ (by linarith)
  have hsv : ((3:ℝ) / 2) ^ (2 * (b * v) / 2) = B ^ v := by
    rw [show 2 * (b * v) / 2 = b * v by omega, pow_mul, hB]
  have hle : 2 * (b * v) ≤ 2 * (b * (v + 1)) := by
    have : b * v ≤ b * (v + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  by_cases hlm : l ≤ m
  · left
    exact (short_row hD hT hI hbl.1 h0 hn (Cut.down hbl.2.1 hle) (Cut.down hbl.2.2.1 hle) hlm).mono
      subset_rfl (by norm_num)
  by_cases hin : Inner D (2 * (b * v)) x l
  swap
  · left
    exact (Made.one (Or.inl ⟨x, l, blk_of hle hbl hin, h0, hn, rfl⟩)).mono subset_rfl (by norm_num)
  obtain ⟨q, q1, q2, q3, q4⟩ := last_merge hbl hle hin
  obtain ⟨k, hk, hw⟩ := mk_win q4 q3 h0 hn
  have hlen := merge_len q4 hw hk
  set j := q / 2 with hj
  have hbv : b * (v + 1) = b * v + b := by ring
  have j1 : b * v ≤ j := by omega
  have j2 : j < b * v + b := by omega
  have hjv : j / b = v := by
    rw [Nat.div_eq_iff (by omega)]
    constructor
    · rw [mul_comm]; exact j1
    · rw [mul_comm]; omega
  have hsj : ((3:ℝ) / 2) ^ j ≤ B * B ^ v := by
    have : B * B ^ v = ((3:ℝ) / 2) ^ (b * v + b) := by rw [hB, pow_add, pow_mul]; ring
    rw [this]; exact pow_le_pow_right₀ (by norm_num) j2.le
  have hsj' : B ^ v ≤ ((3:ℝ) / 2) ^ j := by
    have : B ^ v = ((3:ℝ) / 2) ^ (b * v) := by rw [hB, pow_mul]
    rw [this]; exact pow_le_pow_right₀ (by norm_num) j1
  have hu : ((D.u j : ℕ) : ℝ) ≤ ((3:ℝ) / 2) ^ j := by rw [hD j]; exact Nat.floor_le (by positivity)
  have hl1 : (l:ℝ) ≤ k * (B * B ^ v) := by
    have : (l:ℝ) ≤ k * D.u j := by exact_mod_cast hlen
    refine this.trans (mul_le_mul_of_nonneg_left (hu.trans hsj) (by positivity))
  have hl2 : B ^ 2 * B ^ v < l := hm.trans_lt (by exact_mod_cast not_le.1 hlm)
  have hkB : B < k := by
    have h1 : B * (B * B ^ v) < k * (B * B ^ v) := by nlinarith
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hcost : ∀ N : ℕ, 13 + 12 * (k * B) ≤ (N:ℝ) → Made (BW D (2 * (b * v))) N (wd D x l) := by
    intro N hN
    have h1 := row_len hD (q := 2 * (b * v)) (a := x) (b := x + l) (N := N)
      (Cut.down hbl.2.1 hle) (Cut.down hbl.2.2.1 hle) (by have := hbl.1; omega) h0 hn (by
        rw [hsv, show ((x + l - x : ℤ) : ℝ) = l by push_cast; ring]
        have : (l:ℝ) / B ^ v ≤ k * B := by rw [div_le_iff₀ (by linarith)]; linarith
        linarith)
    rwa [show (x + l - x).toNat = l by omega] at h1
  have hkn : k ≤ D.n := by
    have h1 := hw.2.2.2.2.2
    have h2 : (cuts D q x (x + l)).card ≤ (Ioo x (x + l)).card := card_filter_le _ _
    rw [Int.card_Ioo] at h2
    have := hbl.1
    omega
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · -- a run
    have hqj : q = 2 * j := by omega
    rw [hqj] at q3 q4 hw
    have hR : Run D j (lb D (2 * j) x 0) k := ⟨x, l, q4, hw, rfl⟩
    by_cases hk14 : k < 2 ^ 14
    · left
      refine (hcost (2 ^ 32) ?_).mono Set.subset_union_left le_rfl
      have h1 : (k:ℝ) ≤ 2 ^ 14 := by exact_mod_cast hk14.le
      have h2 : (k:ℝ) * B ≤ 2 ^ 14 * 2 ^ 14 := by gcongr; linarith
      push_cast
      norm_num at h2 ⊢
      linarith
    · right; right
      obtain ⟨r1, r2⟩ := run_word (by omega) q4 hw
      refine ⟨x, l, j, k, lb D (2 * j) x 0, hbl, h0, hn, hin, rfl, hjv, hR, not_lt.1 hk14, ?_, ?_⟩
      · rw [lb, wd_lab]; exact r2
      · have hsc := hR.scale hD (by omega)
        have h5 : (lb D (2 * j) x 0).length = len D (2 * j) x := by simp [lb, lab, pt]
        rw [h5] at hsc
        have hB4 : 13 ≤ B ^ 4 := by
          calc (13:ℝ) ≤ (9/4) ^ 4 := by norm_num
            _ ≤ _ := by gcongr
        have hK0 : K ≠ 0 := by rintro rfl; simp at hK; linarith
        have hkk : B ^ Nat.log K k ≤ k := by
          calc B ^ Nat.log K k ≤ (K:ℝ) ^ Nat.log K k := by gcongr
            _ ≤ k := by exact_mod_cast Nat.pow_log_le_self K (by omega)
        have hl3 : (k:ℝ) * B ^ v ≤ 13 * l := by
          have : (l:ℝ) = k * len D (2 * j) x := by exact_mod_cast r1
          rw [this]; nlinarith
        set N := Nat.log K k
        have sub : (range (max 2 (N - 4))).image (fun i => v + 1 + i) ⊆
            (range (V + 1)).filter fun v' => v + 1 ≤ v' ∧ B ^ v' ≤ l := by
          intro v' hv'
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hv'
          have hi := mem_range.1 hi
          have hlB : B ^ (v + 1 + i) ≤ l := by
            rcases lt_max_iff.1 hi with hi | hi
            · refine le_trans ?_ hl2.le
              rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
            · have h1 : 13 * B ^ (v + 1 + i) ≤ B ^ v * B ^ N := by
                calc 13 * B ^ (v + 1 + i) ≤ B ^ 4 * B ^ (v + 1 + i) := by gcongr
                  _ = B ^ (4 + (v + 1 + i)) := (pow_add _ _ _).symm
                  _ ≤ B ^ (v + N) := pow_le_pow_right₀ (by linarith) (by omega)
                  _ = _ := pow_add _ _ _
              have h2 : B ^ v * B ^ N ≤ k * B ^ v := by nlinarith
              linarith
          have : v + 1 + i ≤ V := hV _ (hlB.trans (by exact_mod_cast (by omega : l ≤ D.n)))
          exact mem_filter.2 ⟨mem_range.2 (by omega), by omega, hlB⟩
        have := card_le_card sub
        rw [card_image_of_injective _ (fun a a' h => by simpa using h), card_range] at this
        omega
  · -- a group
    have hqj : q = 2 * j + 1 := by omega
    rw [hqj] at q3 q4 hw
    right; left
    refine ⟨j, k, _, hjv, hkB, hk, hkn, ⟨x, l, q4, hw, rfl⟩, wd_lab _ _ _, hcost _ ?_⟩
    refine le_trans ?_ (Nat.le_ceil _)
    nlinarith

/-- charging of the digits to later levels -/
theorem charge (hD : Scaled D) {b V : ℕ} {B : ℝ} {K : ℕ} (hB : B = ((3:ℝ) / 2) ^ b)
    (F : Finset (ℕ × List α)) (x : ℕ × List α → ℤ) (l : ℕ × List α → ℕ)
    (hF : ∀ a ∈ F, ∃ j k X, RunW D b a.1 B K V (x a) (l a) j k X a.2) :
    ∑ a ∈ F, ((range (V + 1)).filter fun v' => a.1 + 1 ≤ v' ∧ B ^ v' ≤ l a).card ≤
      ∑ v' ∈ range (V + 1), (Wset D (2 * (b * v')) 1).ncard := by
  have fin : ∀ v', (Wset D (2 * (b * v')) 1).Finite := fun v' => (windows_len hD _ 1).1
  have e : ∀ v', (Wset D (2 * (b * v')) 1).ncard = (fin v').toFinset.card := fun v' =>
    Set.ncard_eq_toFinset_card _ (fin v')
  simp only [e]
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ (by norm_num)
  rw [← card_sigma, ← card_sigma]
  have long : ∀ a ∈ F, ∀ v', a.1 + 1 ≤ v' → B ^ v' ≤ l a →
      Blk (H D (2 * (b * v'))) (2 * (b * v')) (x a) (l a) := by
    intro a ha v' h1 h2
    obtain ⟨j, k, X, r1, -⟩ := hF a ha
    have hle : b * (a.1 + 1) ≤ b * v' := Nat.mul_le_mul_left _ h1
    have := stay r1 (2 * (b * v') - 2 * (b * (a.1 + 1))) (fun i hi => ?_)
    · rwa [show 2 * (b * (a.1 + 1)) + (2 * (b * v') - 2 * (b * (a.1 + 1))) = 2 * (b * v') by omega] at this
    · have hu : ((D.u ((2 * (b * (a.1 + 1)) + i) / 2) : ℕ) : ℝ) ≤
          ((3:ℝ) / 2) ^ ((2 * (b * (a.1 + 1)) + i) / 2) := by
        rw [hD]; exact Nat.floor_le (by positivity)
      have h3 : ((3:ℝ) / 2) ^ ((2 * (b * (a.1 + 1)) + i) / 2) < ((3:ℝ) / 2) ^ (b * v') :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      rw [pow_mul, ← hB] at h3
      exact_mod_cast (hu.trans_lt h3).trans_le h2
  refine card_le_card_of_injOn
    (fun y => ⟨y.2, lab D (H D (2 * (b * y.2))) (x y.1) (l y.1)⟩) (fun y hy => ?_) ?_
  · obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hy)
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 h2
    obtain ⟨j, k, X, r1, r2, r3, -⟩ := hF _ h1
    exact mem_coe.2 (mem_sigma.2 ⟨h3, (Set.Finite.mem_toFinset _).2
      ⟨_, _, blk_win (long _ h1 _ h4 h5) r2 r3, rfl⟩⟩)
  · rintro ⟨a, v₁⟩ hy ⟨a', v₂⟩ hy' he
    obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hy)
    obtain ⟨h1', h2'⟩ := mem_sigma.1 (mem_coe.1 hy')
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 h2
    obtain ⟨h3', h4', h5'⟩ := mem_filter.1 h2'
    simp only [Sigma.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have he := eq_of_heq he
    simp only at h1 h1' h4 h4' h5 h5' he
    obtain ⟨j, k, X, r1, r2, r3, r4, r5, -⟩ := hF _ h1
    obtain ⟨j', k', X', r1', r2', r3', r4', r5', -⟩ := hF _ h1'
    have hl : l a = l a' := by simpa [lab] using congrArg List.length he
    have hw : a.2 = a'.2 := by
      rw [← r5, ← r5', ← wd_lab (H D (2 * (b * v₁))), he, wd_lab]
    have b1 := long a h1 v₁ h4 h5
    have b2 := long a' h1' v₁ h4' h5'
    have lt_no : ∀ a₁ a₂ : ℕ × List α, l a₁ = l a₂ → a₁.1 < a₂.1 → a₂.1 + 1 ≤ v₁ →
        Agree D (H D (2 * (b * v₁))) (x a₂) (x a₂ + l a₂) (x a₁ - x a₂) →
        Inner D (2 * (b * a₂.1)) (x a₂) (l a₂) →
        ¬ Inner D (2 * (b * (a₁.1 + 1))) (x a₁) (l a₁) → False := by
      intro a₁ a₂ e1 hlt hle g hin hno
      obtain ⟨z, z1, z2, z3⟩ := hin
      apply hno
      refine ⟨z + (x a₁ - x a₂), by omega, by omega, ?_⟩
      have l1 : 2 * (b * (a₁.1 + 1)) ≤ 2 * (b * a₂.1) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlt)
      have l2 : 2 * (b * a₂.1) ≤ 2 * (b * v₁) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      have z4 := Cut.down z3 l1
      unfold Cut at z4 ⊢
      rw [H_low (l1.trans l2)] at z4 ⊢
      rw [← g.2 z z1.le (by omega)]
      exact z4
    have hv : a.1 = a'.1 := by
      rcases lt_trichotomy a.1 a'.1 with h | h | h
      · exfalso
        have g := lab_agree (D := D) (h := H D (2 * (b * v₁))) (p := x a') (p' := x a) (L := l a')
          (by rw [← he, hl]) (by rw [b2.2.2.1, ← hl, b1.2.2.1])
        exact lt_no a a' hl h h4' g r4' (not_inner r1)
      · exact h
      · exfalso
        have g := lab_agree (D := D) (h := H D (2 * (b * v₁))) (p := x a) (p' := x a') (L := l a)
          (by rw [he, hl]) (by rw [b1.2.2.1, hl, b2.2.2.1])
        exact lt_no a' a hl.symm h h4 g r4 (not_inner r1')
    have : a = a' := Prod.ext hv hw
    subst this
    rfl

end Grammar.Parts
