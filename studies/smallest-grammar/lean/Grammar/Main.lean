import Grammar.Main2

/-! # Theorem 1.1 with polynomial time -/

namespace Grammar

/-- the program as an abstract function -/
theorem exists_fun : ∃ f : List ℕ → List (List (ℕ ⊕ ℕ)), PT f ∧ ∃ C : ℝ, 0 < C ∧ ∀ T : List ℕ, T ≠ [] →
    Generates (f T) T ∧ Bd T C (size (f T)) := by
  obtain ⟨cP, cM, cZ, C, hC, h⟩ := Parts.prog_spec
  generalize 2 ^ 14 = c14 at h
  exact ⟨fun T => prog 1300 c14 cP cM cZ T, pt_prog 1300 c14 cP cM cZ, C, hC, h⟩

theorem enc_gram (G : Gram ℕ) : encGram G = Enc.enc G := rfl

theorem enc_start (T : List ℕ) : start (encString T) 0 = Enc.enc T := rfl

/-- the running time in the length and the sum of the letters -/
theorem time_bound (k : ℕ) (T : List ℕ) : k * (esz T + 1) ^ k ≤ (k * 2 ^ k + k) * (T.length + T.sum + 1) ^ (k * 2 ^ k + k) := by
  rw [esz_nats]
  calc k * (2 * T.sum + 2 * T.length + 1 + 1) ^ k = k * (2 * (T.length + T.sum + 1)) ^ k := by
        rw [show 2 * T.sum + 2 * T.length + 1 + 1 = 2 * (T.length + T.sum + 1) by ring]
    _ = k * 2 ^ k * (T.length + T.sum + 1) ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))

/-- Theorem 1.1 with polynomial time -/
theorem main_poly : MainPoly := by
  obtain ⟨f, ⟨⟨k, hk⟩, -⟩, C, hC, h⟩ := exists_fun
  obtain ⟨c, hc⟩ := hk 0
  refine ⟨c, k * 2 ^ k + k, C * 107000 * 242, fun T h0 => ?_⟩
  obtain ⟨s, t, r1, r2, -, r4⟩ := hc (start (encString T)) T (enc_start T)
  obtain ⟨g1, g2⟩ := h T h0
  have b1 := bound_g h0 hC g2
  have b2 := bound_gamma h0 hC g2
  have b3 := bound_delta h0 hC g2
  have up : ∀ x y : ℝ, 0 ≤ y → y ≤ C * 107000 * x → y ≤ C * 107000 * 242 * x := fun x y h1 h2 => by linarith
  refine ⟨f T, s, t, r1, r2.trans (enc_gram _).symm, ?_, g1, up _ _ (Nat.cast_nonneg _) b1, up _ _ (Nat.cast_nonneg _) b2, b3⟩
  exact r4.trans (time_bound k T)

end Grammar
