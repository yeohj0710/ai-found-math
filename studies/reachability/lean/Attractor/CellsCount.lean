import Mathlib
import Attractor.CodeC

/-! # Lemma 3.1 for cores: the bits of a tree, level by level -/

open Finset

namespace Attractor

/-- the first `i` letters of a path -/
def pre {r c : ℕ} (i : ℕ) (f : Fin r → Fin c) : Fin r → Option (Fin c) :=
  fun t => if (t : ℕ) < i then some (f t) else none

theorem cells_le {c : ℕ} : ∀ (r : ℕ) (D : Finset (Fin r → Fin c)), D.Nonempty →
    cells r D ≤ ∑ i ∈ range r, (D.image (pre i)).card
  | 0, D, _ => by simp [cells]
  | r + 1, D, hD => by
    rw [cells, sum_range_succ', add_comm]
    have h0 : 1 ≤ (D.image (pre 0)).card := card_pos.2 (hD.image _)
    refine Nat.add_le_add ?_ h0
    have h1 : ∀ i ∈ range r, ∑ a, ((branch D a).image (pre i)).card ≤ (D.image (pre (i + 1))).card := by
      intro i _
      rw [← card_sigma]
      refine card_le_card_of_injOn
        (fun p => (Fin.cons (some p.1) p.2 : Fin (r + 1) → Option (Fin c))) ?_ ?_
      · rintro ⟨a, h⟩ hp
        obtain ⟨g, hg, rfl⟩ := mem_image.1 (mem_sigma.1 hp).2
        refine mem_coe.2 (mem_image.2 ⟨Fin.cons a g, (mem_filter.1 hg).2, ?_⟩)
        funext t
        refine Fin.cases ?_ (fun t => ?_) t
        · simp [pre]
        · simp [pre]
      · rintro ⟨a, h⟩ - ⟨a', h'⟩ - e
        obtain ⟨e1, e2⟩ := Fin.cons_inj.1 e
        simp only [Option.some.injEq] at e1
        simp only at e2
        subst e1; subst e2; rfl
    refine le_trans ?_ (sum_le_sum h1)
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    split_ifs with h
    · exact cells_le r _ h
    · exact Nat.zero_le _

theorem pre_dig {r x y x' y' i : ℕ} (hi : i ≤ r) (h1 : x / 2 ^ (r - i) = x' / 2 ^ (r - i))
    (h2 : y / 2 ^ (r - i) = y' / 2 ^ (r - i)) : pre i (dig r x y) = pre i (dig r x' y') := by
  funext t
  unfold pre
  split_ifs with ht
  · have e : 2 ^ (r - 1 - (t:ℕ)) = 2 ^ (r - i) * 2 ^ (i - 1 - (t:ℕ)) := by
      rw [← pow_add]; congr 1; omega
    have hx : x / 2 ^ (r - 1 - (t:ℕ)) = x' / 2 ^ (r - 1 - (t:ℕ)) := by
      rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1]
    have hy : y / 2 ^ (r - 1 - (t:ℕ)) = y' / 2 ^ (r - 1 - (t:ℕ)) := by
      rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h2]
    simp only [dig, hx, hy]
  · rfl

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α]

open scoped Classical

/-- the occupied cells of side `k` of the relation of `U` -/
noncomputable def occ (T : ℤ → α) (u m : ℕ) (U : List α) (k : ℕ) : Finset (ℕ × ℕ) :=
  (Rel T u m U).image fun q => (rkL T u m U q.1 / k, rkR T u m U q.2 / k)

theorem cells_Dg {T : ℤ → α} {u m : ℕ} {U : List α} (h : (Rel T u m U).Nonempty) (r : ℕ) :
    cells r (Dg T u m U r) ≤ ∑ j ∈ range r, (occ T u m U (2 ^ (j + 1))).card := by
  refine (cells_le r _ (h.image _)).trans ?_
  rw [← sum_range_reflect]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.1 hj
  unfold occ
  try unfold Dg
  rw [image_image]
  -- the path up to depth `i` is a function of the quotients
  refine card_le_card_of_surjOn
    (fun p : ℕ × ℕ => if hp : ∃ q ∈ Rel T u m U, (rkL T u m U q.1 / 2 ^ (j + 1),
      rkR T u m U q.2 / 2 ^ (j + 1)) = p then
        pre (r - 1 - j) (dig r (rkL T u m U hp.choose.1) (rkR T u m U hp.choose.2)) else
        fun _ => none) ?_
  intro f hf
  obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hf)
  refine ⟨_, mem_coe.2 (mem_image_of_mem _ hq), ?_⟩
  have hp : ∃ q' ∈ Rel T u m U, (rkL T u m U q'.1 / 2 ^ (j + 1), rkR T u m U q'.2 / 2 ^ (j + 1)) =
      (rkL T u m U q.1 / 2 ^ (j + 1), rkR T u m U q.2 / 2 ^ (j + 1)) := ⟨q, hq, rfl⟩
  simp only [hp, dite_true, Function.comp]
  obtain ⟨-, h2⟩ := hp.choose_spec
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
  have e : r - (r - 1 - j) = j + 1 := by omega
  exact pre_dig (by omega) (by rw [e]; exact h3) (by rw [e]; exact h4)

theorem occ_noncrit {T : ℤ → α} {u m : ℕ} {U : List α} {k : ℕ} (hk : 0 < k)
    (h : min (LL T u m U).card (RR T u m U).card ≤ k) :
    (occ T u m U k).card ≤ max (LL T u m U).card (RR T u m U).card / k + 1 := by
  set c := max (LL T u m U).card (RR T u m U).card with hc
  have hq : ∀ q ∈ Rel T u m U, rkL T u m U q.1 < (LL T u m U).card ∧
      rkR T u m U q.2 < (RR T u m U).card := fun q hq =>
    ⟨rk_lt_card (mem_product.1 (mem_filter.1 hq).1).1, rk_lt_card (mem_product.1 (mem_filter.1 hq).1).2⟩
  rcases min_le_iff.1 h with h1 | h1
  · have sub : occ T u m U k ⊆ ({0} : Finset ℕ) ×ˢ range (c / k + 1) := by
      intro p hp
      obtain ⟨q, hq', rfl⟩ := mem_image.1 hp
      obtain ⟨a, b⟩ := hq q hq'
      refine mem_product.2 ⟨mem_singleton.2 (Nat.div_eq_of_lt (a.trans_le h1)), mem_range.2 ?_⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (b.le.trans (le_max_right _ _)))
    simpa using card_le_card sub
  · have sub : occ T u m U k ⊆ range (c / k + 1) ×ˢ ({0} : Finset ℕ) := by
      intro p hp
      obtain ⟨q, hq', rfl⟩ := mem_image.1 hp
      obtain ⟨a, b⟩ := hq q hq'
      refine mem_product.2 ⟨mem_range.2 ?_, mem_singleton.2 (Nat.div_eq_of_lt (b.trans_le h1))⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (a.le.trans (le_max_left _ _)))
    simpa using card_le_card sub

theorem halves (c : ℕ) : ∀ r, ∑ j ∈ range r, c / 2 ^ (j + 1) ≤ c := by
  have key : ∀ r, ∑ j ∈ range r, c / 2 ^ (j + 1) + c / 2 ^ r ≤ c := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      have h : c / 2 ^ (r + 1) = c / 2 ^ r / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      omega
  exact fun r => (Nat.le_add_right _ _).trans (key r)

/-- Lemma 3.1 and the split into critical and other cells -/
theorem cells_core {T : ℤ → α} {u m : ℕ} {U : List α} (h : (Rel T u m U).Nonempty) :
    cells (lev T u m U) (Dg T u m U (lev T u m U)) ≤
      2 * ((LL T u m U).card + (RR T u m U).card) +
      ∑ j ∈ (range (lev T u m U)).filter
          (fun j => 2 ^ (j + 1) < min (LL T u m U).card (RR T u m U).card),
        (occ T u m U (2 ^ (j + 1))).card := by
  set c := max (LL T u m U).card (RR T u m U).card with hc
  have hcle : c ≤ (LL T u m U).card + (RR T u m U).card := max_le (by omega) (by omega)
  refine (cells_Dg h _).trans ?_
  rw [← sum_filter_add_sum_filter_not (range (lev T u m U))
    (fun j => 2 ^ (j + 1) < min (LL T u m U).card (RR T u m U).card), add_comm]
  refine Nat.add_le_add_right ?_ _
  calc _ ≤ ∑ j ∈ (range (lev T u m U)).filter
          (fun j => ¬ 2 ^ (j + 1) < min (LL T u m U).card (RR T u m U).card), (c / 2 ^ (j + 1) + 1) :=
        sum_le_sum fun j hj => occ_noncrit (by positivity) (not_lt.1 (mem_filter.1 hj).2)
    _ ≤ ∑ j ∈ range (lev T u m U), (c / 2 ^ (j + 1) + 1) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ c + lev T u m U := by
        rw [sum_add_distrib]
        have := halves c (lev T u m U)
        simp only [sum_const, card_range, smul_eq_mul, mul_one]
        omega
    _ ≤ 2 * c := by
        have : lev T u m U ≤ c := by
          unfold lev
          rw [← hc]
          exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
        omega
    _ ≤ _ := by omega

/-- the length of the code of a step -/
theorem codeC_length {K : ℕ} (σ : Equiv.Perm (Key K α)) (T : ℤ → α) {u m : ℕ} (hm : 8 * u ≤ m) :
    (codeC σ T u m).length ≤ 4 * ∑ U ∈ cores σ T u,
      (2 * ((LL T u m U).card + (RR T u m U).card) +
      ∑ j ∈ (range (lev T u m U)).filter
          (fun j => 2 ^ (j + 1) < min (LL T u m U).card (RR T u m U).card),
        (occ T u m U (2 ^ (j + 1))).card) := by
  unfold codeC
  rw [List.length_flatMap]
  have h1 : ((cores σ T u).toList.map fun U =>
      (enc (lev T u m U) (Dg T u m U (lev T u m U))).length).sum =
      ∑ U ∈ cores σ T u, (enc (lev T u m U) (Dg T u m U (lev T u m U))).length := by
    exact Finset.sum_map_toList _ _
  rw [h1, mul_sum]
  refine sum_le_sum fun U hU => ?_
  rw [enc_length]
  refine Nat.mul_le_mul_left _ (cells_core ?_)
  obtain ⟨-, j, -, rfl⟩ := mem_filter.1 hU
  exact ⟨_, rel_mem hm j⟩

end Attractor
