import Grammar.ColourStep

/-! # One stage of the program -/

open Classical Finset

namespace Grammar.Parts

section
variable {α : Type} {D : Data α}

/-- a long coarse block -/
theorem coarse2 (hD : Scaled D) {b v m V : ℕ} {B : ℝ} {K : ℕ}
    (hb : 2 ≤ b) (hB : B = ((3:ℝ) / 2) ^ b) (hK : B ≤ K)
    (hm : B ^ 2 * B ^ v ≤ m) (hV : ∀ v', B ^ v' ≤ D.n → v' ≤ V)
    {x : ℤ} {l : ℕ} (hbl : Blk (H D (2 * (b * (v + 1)))) (2 * (b * (v + 1))) x l) (h0 : 0 ≤ x) (hn : x + l ≤ D.n)
    (hlm : ¬ l ≤ m) :
    Cheap D b v ∅ m (wd D x l) ∨ (∃ j k L, GrpW D b v B j k L (wd D x l)) ∨
      ∃ x' l' j k X, RunW D b v B K V x' l' j k X (wd D x l) := by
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

end

/-! ## Tables -/

/-- write `X` and the powers `X^(a K^i)`, `1 ≤ a ≤ K`, `i < N` -/
def tcmds (K : ℕ) (x : List ℕ × ℕ) : List (List ℕ × List (List ℕ)) :=
  (x.1, []) :: (List.range x.2).flatMap fun i => (List.range K).map fun a => (pw x.1 ((a + 1) * K ^ i), [])

section
variable {C0 : ℕ} {κ : List ℕ → ℕ} {LL : Finset (List ℕ)} {R N : ℕ}

theorem tab_row {K : ℕ} {X : List ℕ} {i : ℕ} {A : Set (List ℕ)} (hA : pw X (K ^ i) ∈ A) (hκ : ∀ w, 2 ≤ κ w)
    (K' : ℕ) : GoodL C0 κ LL R N A ((List.range K').map fun a => (pw X ((a + 1) * K ^ i), [])) := by
  induction K' with
  | zero => trivial
  | succ a ih =>
    rw [List.range_succ, List.map_append]
    refine ih.append ⟨Or.inr (Or.inl ⟨rfl, ?_⟩), trivial⟩
    have h1 : Made (A ∪ {w | w ∈ ((List.range a).map fun a => ((pw X ((a + 1) * K ^ i), []) :
        List ℕ × List (List ℕ))).map Prod.fst}) 1 (pw X (K ^ i)) := Made.one (Or.inl hA)
    rcases a with _ | a
    · simp only [zero_add, one_mul]
      exact h1.mono subset_rfl ((by norm_num : 1 ≤ 2).trans (hκ _))
    · have h2 := (Made.one (S := A ∪ {w | w ∈ ((List.range (a + 1)).map fun a => ((pw X ((a + 1) * K ^ i), []) :
        List ℕ × List (List ℕ))).map Prod.fst}) (w := pw X ((a + 1) * K ^ i)) (Or.inr (by
          simp only [List.map_map, Set.mem_setOf_eq, List.mem_map, List.mem_range, Function.comp]
          exact ⟨a, by omega, rfl⟩))).append h1
      rw [← pw_add, ← Nat.succ_mul] at h2
      exact h2.mono subset_rfl (hκ _)

theorem tcmds_good {K : ℕ} (hK : 1 ≤ K) {x : List ℕ × ℕ} {A : Set (List ℕ)} {R' : ℕ} (hκ : ∀ w, 2 ≤ κ w)
    (hκ' : ∀ w, R' ≤ κ w) (hx : Made A R' x.1) : GoodL C0 κ LL R N A (tcmds K x) := by
  refine ⟨Or.inr (Or.inl ⟨rfl, hx.mono subset_rfl (hκ' _)⟩), ?_⟩
  obtain ⟨X, M⟩ := x
  simp only
  have key : ∀ M, GoodL C0 κ LL R N (A ∪ {X}) ((List.range M).flatMap fun i =>
      (List.range K).map fun a => (pw X ((a + 1) * K ^ i), [])) ∧
      pw X (K ^ M) ∈ (A ∪ {X}) ∪ {w | w ∈ ((List.range M).flatMap fun i =>
        (List.range K).map fun a => ((pw X ((a + 1) * K ^ i), []) : List ℕ × List (List ℕ))).map Prod.fst} := by
    intro M
    induction M with
    | zero => exact ⟨trivial, Or.inl (Or.inr (by simp [pw_one]))⟩
    | succ M ih =>
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨ih.1.append (tab_row ih.2 hκ K), Or.inr ?_⟩
      simp only [List.map_append, List.mem_append, Set.mem_setOf_eq, List.map_map]
      right
      refine List.mem_map.2 ⟨K - 1, List.mem_range.2 (by omega), ?_⟩
      simp only [Function.comp]
      rw [Nat.sub_add_cancel hK, pow_succ, mul_comm]
  exact (key M).1

theorem tcmds_words {K : ℕ} (hK : 1 ≤ K) (x : List ℕ × ℕ) (hx : 1 ≤ x.2) (w : List ℕ) :
    w ∈ (tcmds K x).map Prod.fst ↔ w ∈ Tab x.1 K x.2 := by
  unfold tcmds Tab
  simp only [List.map_cons, List.mem_cons, List.map_flatMap, List.mem_flatMap, List.map_map, List.mem_map,
    List.mem_range, Function.comp, Set.mem_setOf_eq]
  constructor
  · rintro (rfl | ⟨i, hi, a, ha, rfl⟩)
    · exact ⟨1, 0, le_rfl, hK, hx, by simp [pw_one]⟩
    · exact ⟨a + 1, i, by omega, by omega, hi, rfl⟩
  · rintro ⟨a, i, a1, a2, hi, rfl⟩
    exact Or.inr ⟨i, hi, a - 1, by omega, by rw [Nat.sub_add_cancel a1]⟩

end

end Grammar.Parts
