import Mathlib

/-!
# Lemma 4.3, the counting part: a center or run serves at most nine cells
-/

open Finset

namespace Attractor

/-- ranks in one interval of at most `k` ranks lie in the same or in neighbouring blocks -/
theorem blocks_near {k lo r r' : ℕ} (hk : 0 < k) (h1 : lo ≤ r) (h2 : r < lo + k)
    (h1' : lo ≤ r') (h2' : r' < lo + k) : r / k ≤ r' / k + 1 := by
  calc r / k ≤ (r' + k) / k := Nat.div_le_div_right (by omega)
    _ = r' / k + 1 := Nat.add_div_right _ hk

/-- Lemma 4.3: the cells `(block of L, block of R)` that a witness with actual ranks `(l, r)` serves -/
theorem nine_cells {k l r : ℕ} (hk : 0 < k) (F : Finset (ℕ × ℕ))
    (hF : ∀ c ∈ F, ∃ x y lo lo' : ℕ, c = (x / k, y / k) ∧
      (lo ≤ x ∧ x < lo + k ∧ lo ≤ l ∧ l < lo + k) ∧
      (lo' ≤ y ∧ y < lo' + k ∧ lo' ≤ r ∧ r < lo' + k)) : F.card ≤ 9 := by
  have sub : F ⊆ Icc (l / k - 1) (l / k + 1) ×ˢ Icc (r / k - 1) (r / k + 1) := by
    intro c hc
    obtain ⟨x, y, lo, lo', rfl, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hF c hc
    have h1 := blocks_near hk a1 a2 a3 a4
    have h2 := blocks_near hk a3 a4 a1 a2
    have h3 := blocks_near hk b1 b2 b3 b4
    have h4 := blocks_near hk b3 b4 b1 b2
    exact mem_product.2 ⟨mem_Icc.2 ⟨Nat.sub_le_iff_le_add.2 h2, h1⟩,
      mem_Icc.2 ⟨Nat.sub_le_iff_le_add.2 h4, h3⟩⟩
  refine (card_le_card sub).trans ?_
  rw [card_product, Nat.card_Icc, Nat.card_Icc]
  exact Nat.mul_le_mul (show _ ≤ 3 by omega) (show _ ≤ 3 by omega)

end Attractor
