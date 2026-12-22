import Mathlib
import Attractor.Potential

/-!
# Words of the extended text, Lemma 2.1, and the change of scale used in Lemma 4.2
-/

open Finset

namespace Attractor

/-- the word of length `m` at position `a` of the bi-infinite text -/
def word (T : ℤ → ℕ) (m : ℕ) (a : ℤ) : Fin m → ℕ := fun i => T (a + i)

/-- `p` lies in some occurrence of `w` -/
def Touches (T : ℤ → ℕ) {m : ℕ} (w : Fin m → ℕ) (p : ℤ) : Prop :=
  ∃ a : ℤ, word T m a = w ∧ a ≤ p ∧ p < a + m

open Classical in
/-- Lemma 2.1: at most `m * G` different words of length `m` occur -/
theorem card_words_le (T : ℤ → ℕ) (m : ℕ) (P : Finset ℤ) (μ : ℤ → ℝ) (hμ : ∀ p ∈ P, 0 ≤ μ p)
    (W : Finset (Fin m → ℕ))
    (cov : ∀ w ∈ W, 1 ≤ ∑ p ∈ P.filter (fun p => Touches T w p), μ p) :
    (W.card : ℝ) ≤ m * ∑ p ∈ P, μ p := by
  have few : ∀ p : ℤ, ((W.filter fun w => Touches T w p).card : ℝ) ≤ m := by
    intro p
    have sub : (W.filter fun w => Touches T w p) ⊆
        (range m).image fun i : ℕ => word T m (p - i) := by
      intro w hw
      obtain ⟨a, h1, h2, h3⟩ := (mem_filter.1 hw).2
      refine mem_image.2 ⟨(p - a).toNat, mem_range.2 (by omega), ?_⟩
      rw [← h1]
      congr 1
      omega
    have := (card_le_card sub).trans card_image_le
    rw [card_range] at this
    exact_mod_cast this
  calc (W.card : ℝ) = ∑ _w ∈ W, (1:ℝ) := by simp
    _ ≤ ∑ w ∈ W, ∑ p ∈ P.filter (fun p => Touches T w p), μ p := sum_le_sum cov
    _ = ∑ p ∈ P, ∑ w ∈ W.filter (fun w => Touches T w p), μ p := by
        simp_rw [sum_filter]
        exact sum_comm
    _ = ∑ p ∈ P, ((W.filter fun w => Touches T w p).card : ℝ) * μ p := by simp
    _ ≤ ∑ p ∈ P, (m:ℝ) * μ p :=
        sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (few p) (hμ p hp)
    _ = m * ∑ p ∈ P, μ p := (mul_sum _ _ _).symm

open Classical in
/-- change of scale: if every long word is covered by `C` windows of the smaller scale,
the ratio of the potentials has bounded mean -/
theorem scale_change {P ι κ : Type*} [Fintype P] [Fintype ι] [Fintype κ] {C : ℕ}
    (μ : P → ℝ) (hμ : ∀ p, 0 < μ p) (Rs : P → ι → Prop) (Rl : P → κ → Prop)
    (xs : ι → ℝ) (xl : κ → ℝ) (hxl : ∀ j, 0 ≤ xl j)
    (zpos : ∀ p, 0 < z Rs xs p)
    (master : ∀ j, ∑ p, (if Rs p j then μ p / z Rs xs p else 0) ≤ 1)
    (win : κ → Fin C → ι) (hwin : ∀ p j, Rl p j → ∃ w, Rs p (win j w)) :
    ∑ p, μ p * (z Rl xl p / z Rs xs p) ≤ C * ∑ j, xl j := by
  have hq : ∀ p, 0 ≤ μ p / z Rs xs p := fun p => (div_pos (hμ p) (zpos p)).le
  calc ∑ p, μ p * (z Rl xl p / z Rs xs p)
      = ∑ p, ∑ j, (if Rl p j then xl j * (μ p / z Rs xs p) else 0) := by
        refine sum_congr rfl fun p _ => ?_
        have : μ p * (z Rl xl p / z Rs xs p) = z Rl xl p * (μ p / z Rs xs p) := by ring
        rw [this]
        conv_lhs => rw [z]
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = ∑ j, xl j * ∑ p, (if Rl p j then μ p / z Rs xs p else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun p _ => by split_ifs <;> simp
    _ ≤ ∑ j, xl j * C := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hxl j)
        calc ∑ p, (if Rl p j then μ p / z Rs xs p else 0)
            ≤ ∑ p, ∑ w : Fin C, (if Rs p (win j w) then μ p / z Rs xs p else 0) := by
              refine sum_le_sum fun p _ => ?_
              have nn : ∀ w ∈ (univ : Finset (Fin C)),
                  0 ≤ (if Rs p (win j w) then μ p / z Rs xs p else 0) := by
                intro w _
                split_ifs
                · exact hq p
                · exact le_rfl
              by_cases h : Rl p j
              · obtain ⟨w, hw⟩ := hwin p j h
                have := single_le_sum nn (mem_univ w)
                simpa [h, hw] using this
              · simpa [h] using sum_nonneg nn
          _ = ∑ w : Fin C, ∑ p, (if Rs p (win j w) then μ p / z Rs xs p else 0) := sum_comm
          _ ≤ ∑ _w : Fin C, (1:ℝ) := sum_le_sum fun w _ => master _
          _ = C := by simp
    _ = C * ∑ j, xl j := by rw [← sum_mul]; ring

end Attractor
