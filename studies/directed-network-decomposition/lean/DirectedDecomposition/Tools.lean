import DirectedDecomposition.ColourStep

/-! Small general lemmas. -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V]

lemma Split.imp {G : V → V → Prop} {L L' : Finset V → Prop} {R D : Finset V} (h : Split G L R D) :
    (∀ S ⊆ R, L S → L' S) → Split G L' R D := by
  induction h with
  | done R hR => intro hi; exact Split.done R (hi R (Subset.refl _) hR)
  | cut t Q L R₂ D₁ D₂ h1 h2 h3 h4 _ _ i1 i2 =>
    intro hi
    exact Split.cut t Q L R₂ D₁ D₂ h1 h2 h3 h4 (i1 fun S hS => hi S (hS.trans (subset_union_left.trans subset_union_left)))
      (i2 fun S hS => hi S (hS.trans subset_union_right))


lemma sum_ind (X : Finset V) (A : Finset V) : ∑ y ∈ X, (if y ∈ A then (1:ℝ) else 0) = ((X ∩ A).card : ℝ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]


lemma pow_lam {n L : ℕ} (hn : 0 < n) (hL : L ≤ n) : (2:ℝ)^L ≤ (1 + (L:ℝ)/n)^n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : (0:ℝ) ≤ (L:ℝ)/n := by positivity
  have h1 : (L:ℝ)/n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hL
  have h2 := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) h0 h1
  rw [mul_one] at h2
  have h3 : ((1:ℝ)+1)^((L:ℝ)/n) = (2:ℝ)^((L:ℝ)/n) := by norm_num
  rw [h3] at h2
  calc (2:ℝ)^L = ((2:ℝ)^((L:ℝ)/n))^n := by
        rw [← Real.rpow_natCast ((2:ℝ)^((L:ℝ)/n)) n, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hn'.ne', Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 n

end Decomp
