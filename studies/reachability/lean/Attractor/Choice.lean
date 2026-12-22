import Mathlib

/-!
# The last step of Theorem 4.12: Markov's inequality and a fixed list of indices
-/

open Finset

namespace Attractor

variable {S Ω : Type*} [Fintype S] [Fintype Ω]

/-- Markov: at least half of the indices cost at most twice the mean -/
theorem markov_half (cost : Ω → ℝ) (h0 : ∀ ω, 0 ≤ cost ω) (E : ℝ)
    (hE : ∑ ω, cost ω ≤ E * Fintype.card Ω) [DecidablePred fun ω => 2 * E < cost ω] :
    2 * (univ.filter fun ω => 2 * E < cost ω).card ≤ Fintype.card Ω := by
  classical
  set B := univ.filter fun ω => 2 * E < cost ω with hB
  have h1 : (B.card : ℝ) * (2 * E) ≤ ∑ ω, cost ω := by
    calc (B.card : ℝ) * (2 * E) = ∑ _ω ∈ B, 2 * E := by simp
      _ ≤ ∑ ω ∈ B, cost ω := sum_le_sum fun ω hω => (mem_filter.1 hω).2.le
      _ ≤ ∑ ω, cost ω := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => h0 ω
  rcases B.eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
  · simp [he]
  have hcard : (0:ℝ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨ω₀⟩
  have hE0 : 0 ≤ E := by
    have : 0 ≤ E * Fintype.card Ω := (sum_nonneg fun ω _ => h0 ω).trans hE
    exact nonneg_of_mul_nonneg_left this hcard
  rcases hE0.eq_or_lt with hz | hpos
  · exfalso
    have hs : ∑ ω, cost ω ≤ 0 := by simpa [← hz] using hE
    have h2 : cost ω₀ ≤ ∑ ω, cost ω := single_le_sum (fun ω _ => h0 ω) (mem_univ ω₀)
    have h3 := (mem_filter.1 hω₀).2
    rw [← hz] at h3
    linarith
  · have h2 : (B.card : ℝ) * (2 * E) ≤ E * Fintype.card Ω := h1.trans hE
    have h3 : (2 * B.card : ℝ) ≤ Fintype.card Ω := by
      by_contra hcon
      push_neg at hcon
      nlinarith
    exact_mod_cast h3

/-- a list of `M` indices that serves every string, as soon as there are fewer than `2^M` strings -/
theorem good_list [Nonempty Ω] (Bad : S → Ω → Prop) [∀ s, DecidablePred (Bad s)]
    (hhalf : ∀ s, 2 * (univ.filter (Bad s)).card ≤ Fintype.card Ω)
    (M : ℕ) (hM : Fintype.card S < 2 ^ M) :
    ∃ f : Fin M → Ω, ∀ s, ∃ i, ¬ Bad s (f i) := by
  classical
  by_contra hcon
  push_neg at hcon
  let F : S → Finset (Fin M → Ω) := fun s => Fintype.piFinset fun _ => univ.filter (Bad s)
  have cover : (univ : Finset (Fin M → Ω)) ⊆ univ.biUnion F := by
    intro f _
    obtain ⟨s, hs⟩ := hcon f
    exact mem_biUnion.2 ⟨s, mem_univ _, Fintype.mem_piFinset.2 fun i =>
      mem_filter.2 ⟨mem_univ _, hs i⟩⟩
  have hF : ∀ s, 2 ^ M * (F s).card ≤ Fintype.card Ω ^ M := by
    intro s
    simp only [F, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (hhalf s) M
  have h1 : Fintype.card Ω ^ M ≤ ∑ s, (F s).card := by
    have := (card_le_card cover).trans card_biUnion_le
    simpa using this
  have h2 : 2 ^ M * Fintype.card Ω ^ M ≤ Fintype.card S * Fintype.card Ω ^ M := by
    calc 2 ^ M * Fintype.card Ω ^ M ≤ 2 ^ M * ∑ s, (F s).card := Nat.mul_le_mul_left _ h1
      _ = ∑ s, 2 ^ M * (F s).card := mul_sum _ _ _
      _ ≤ ∑ _s : S, Fintype.card Ω ^ M := sum_le_sum fun s _ => hF s
      _ = Fintype.card S * Fintype.card Ω ^ M := by simp
  have hpos : 0 < Fintype.card Ω ^ M := pow_pos Fintype.card_pos _
  exact absurd (Nat.le_of_mul_le_mul_right h2 hpos) (not_le.2 hM)

end Attractor
