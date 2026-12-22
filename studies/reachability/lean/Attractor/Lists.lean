import Mathlib
import Attractor.Defs

/-! # Words as lists -/

namespace Attractor

variable {α : Type}

@[simp] theorem W_length (T : ℤ → α) (a : ℤ) (m : ℕ) : (W T a m).length = m := by simp [W]

theorem W_getElem (T : ℤ → α) (a : ℤ) (m i : ℕ) (h : i < (W T a m).length) :
    (W T a m)[i] = T (a + i) := by simp [W]

/-- equality of words is agreement of the letters -/
theorem W_eq_iff {T T' : ℤ → α} {a b : ℤ} {m : ℕ} :
    W T a m = W T' b m ↔ ∀ i : ℕ, i < m → T (a + i) = T' (b + i) := by
  constructor
  · intro h i hi
    have h1 := W_getElem T a m i (by simpa using hi)
    have h2 := W_getElem T' b m i (by simpa using hi)
    rw [← h1, ← h2]
    simp only [h]
  · intro h
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [W_getElem, W_getElem]
    exact h i (by simpa using h1)

theorem W_add (T : ℤ → α) (a : ℤ) (k l : ℕ) : W T a (k + l) = W T a k ++ W T (a + k) l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [W_getElem, List.getElem_append]
  split_ifs with h
  · rw [W_getElem]
  · rw [W_getElem]
    congr 1
    simp only [W_length, not_lt] at h ⊢
    omega

/-- letters agree on a shifted integer interval -/
theorem W_eq_iff_int {T T' : ℤ → α} {a b : ℤ} {m : ℕ} :
    W T a m = W T' b m ↔ ∀ x : ℤ, a ≤ x → x < a + m → T x = T' (x + (b - a)) := by
  rw [W_eq_iff]
  constructor
  · intro h x h1 h2
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
    have := h i (by omega)
    rw [show x = a + i by omega, this]
    congr 1; omega
  · intro h i hi
    rw [h (a + i) (by omega) (by omega)]
    congr 1; omega

/-- a subword of equal words -/
theorem W_sub {T T' : ℤ → α} {a b : ℤ} {m : ℕ} (h : W T a m = W T' b m) (c : ℤ) (l : ℕ)
    (h1 : a ≤ c) (h2 : c + l ≤ a + m) : W T c l = W T' (c + (b - a)) l := by
  rw [W_eq_iff_int] at h ⊢
  intro x hx1 hx2
  rw [h x (by omega) (by omega)]
  congr 1; omega

theorem S_mono {T T' : ℤ → α} {m l : ℕ} (hl : l ≤ m) (h : S T m = S T' m) : S T l = S T' l := by
  have key : ∀ {T T' : ℤ → α}, S T m = S T' m → S T l ⊆ S T' l := by
    rintro T T' h _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ : W T a m ∈ S T' m := h ▸ ⟨a, rfl⟩
    exact ⟨a + (b - a), (W_sub hb.symm a l le_rfl (by omega)).symm⟩
  exact Set.Subset.antisymm (key h) (key h.symm)

/-- all words of length `m`, as a finite set -/
noncomputable def allWords (α : Type) [Fintype α] [LinearOrder α] (m : ℕ) : Finset (List α) :=
  (Finset.univ : Finset (Fin m → α)).image List.ofFn

theorem mem_allWords [Fintype α] [LinearOrder α] {m : ℕ} {l : List α} :
    l ∈ allWords α m ↔ l.length = m := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h
    simp
  · rintro rfl
    exact Finset.mem_image.2 ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩

end Attractor
