import Grammar.Rows

/-! # Powers written with tables and digits -/

open Classical Finset

namespace Grammar

variable {α : Type}

theorem Avail.bind {ι : Type} {c : ℕ} {S : Set (List α)} (h : Avail c S) (F : Finset ι)
    (cost : ι → ℕ) (G : ι → Set (List α))
    (hG : ∀ x ∈ F, ∀ c' S', S ⊆ S' → Avail c' S' → Avail (c' + cost x) (S' ∪ G x)) :
    Avail (c + ∑ x ∈ F, cost x) (S ∪ ⋃ x ∈ F, G x) := by
  induction F using Finset.induction_on with
  | empty => simpa using h
  | insert a F ha ih =>
    have h1 := ih fun x hx => hG x (mem_insert_of_mem hx)
    have h2 := hG a (mem_insert_self a F) _ _ Set.subset_union_left h1
    refine h2.mono (by rw [sum_insert ha]; omega) ?_
    rintro w (hw | hw)
    · exact Or.inl (Or.inl hw)
    · obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.1 hw
      rcases mem_insert.1 hx with e | hx
      · exact Or.inr (e ▸ hv)
      · exact Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, hv⟩))

/-- the power `w^k` -/
def pw (w : List α) (k : ℕ) : List α := (List.replicate k w).flatten

theorem pw_add (w : List α) (a b : ℕ) : pw w (a + b) = pw w a ++ pw w b := by
  unfold pw; rw [List.replicate_add, List.flatten_append]

theorem pw_one (w : List α) : pw w 1 = w := by simp [pw]

theorem pw_mul (w : List α) (a b : ℕ) : pw w (a * b) = pw (pw w b) a := by
  induction a with
  | zero => simp [pw]
  | succ a ih => rw [Nat.succ_mul, pw_add, ih, pw_add, pw_one]

/-- the table of `w` for base `K` with `N` rows -/
def Tab (w : List α) (K N : ℕ) : Set (List α) :=
  {v | ∃ a i, 1 ≤ a ∧ a ≤ K ∧ i < N ∧ v = pw w (a * K ^ i)}

theorem table {c : ℕ} {S : Set (List α)} (h : Avail c S) {w : List α} (hw : w ∈ S) {K : ℕ}
    (hK : 1 ≤ K) (N : ℕ) : Avail (c + K * K * N) (S ∪ Tab w K N) := by
  induction N with
  | zero => exact h.mono (by simp) (by rintro v (hv | ⟨a, i, -, -, hi, -⟩); exacts [hv, absurd hi (by omega)])
  | succ N ih =>
    have hb : pw w (K ^ N) ∈ S ∪ Tab w K N := by
      rcases N with _ | N
      · left; simpa [pw_one] using hw
      · right; exact ⟨K, N, hK, le_rfl, by omega, by rw [pow_succ, mul_comm]⟩
    have h1 := ih.family ((Icc 1 K).image fun a => pw w (a * K ^ N)) (fun _ => K) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
      obtain ⟨a1, a2⟩ := mem_Icc.1 ha
      refine ⟨List.replicate a (pw w (K ^ N)), by simp; omega, fun p hp => ?_, (pw_mul w a _).symm,
        by simpa using a2⟩
      rw [List.eq_of_mem_replicate hp]; exact hb)
    refine h1.mono ?_ ?_
    · rw [sum_const, smul_eq_mul]
      have : ((Icc 1 K).image fun a => pw w (a * K ^ N)).card ≤ K :=
        card_image_le.trans (by simp)
      nlinarith [Nat.mul_le_mul_right K this]
    · rintro v (hv | ⟨a, i, a1, a2, hi, rfl⟩)
      · exact Or.inl (Or.inl hv)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Or.inl (Or.inr ⟨a, i, a1, a2, hi, rfl⟩)
        · exact Or.inr (mem_coe.2 (mem_image.2 ⟨a, mem_Icc.2 ⟨a1, a2⟩, rfl⟩))

theorem digits {w : List α} {K : ℕ} (hK : 2 ≤ K) (N : ℕ) : ∀ k, 0 < k → k < K ^ (N + 1) →
    Parts.Made (Tab w K (N + 1)) (N + 1) (pw w k) := by
  induction N with
  | zero =>
    intro k h0 h1
    exact Parts.Made.one ⟨k, 0, h0, by simp at h1; omega, by omega, by simp⟩
  | succ N ih =>
    intro k h0 h1
    have hp : 0 < K ^ (N + 1) := by positivity
    have hsub : Tab w K (N + 1) ⊆ Tab w K (N + 1 + 1) := by
      rintro v ⟨a, i, a1, a2, a3, a4⟩; exact ⟨a, i, a1, a2, by omega, a4⟩
    have hd : k / K ^ (N + 1) < K := by
      rw [Nat.div_lt_iff_lt_mul hp]; rw [pow_succ, mul_comm] at h1; exact h1
    have he := Nat.div_add_mod k (K ^ (N + 1))
    have hm := Nat.mod_lt k hp
    set a := k / K ^ (N + 1)
    set r := k % K ^ (N + 1)
    rcases Nat.eq_zero_or_pos a with ha | ha
    · rw [ha, mul_zero, zero_add] at he
      rw [← he] at h0 ⊢
      exact (ih r h0 hm).mono hsub (by omega)
    · have h2 : pw w (a * K ^ (N + 1)) ∈ Tab w K (N + 1 + 1) := ⟨a, N + 1, ha, hd.le, by omega, rfl⟩
      rcases Nat.eq_zero_or_pos r with hr | hr
      · rw [← he, hr, add_zero, mul_comm]; exact (Parts.Made.one h2).mono subset_rfl (by omega)
      · rw [← he, mul_comm, pw_add]
        exact ((Parts.Made.one h2).append ((ih r hr hm).mono hsub le_rfl)).mono subset_rfl (by omega)

end Grammar
