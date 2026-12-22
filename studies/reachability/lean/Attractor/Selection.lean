import Mathlib

/-!
# Lemma 2.5 (random priorities)

The order of the words is `v ↦ σ v` for a uniformly random permutation `σ`.
-/

open Finset

namespace Attractor

variable {W : Type*} [Fintype W] [LinearOrder W]

/-- `w` comes first among `s` in the order given by `σ` -/
def First (σ : Equiv.Perm W) (s : Finset W) (w : W) : Prop := ∀ v ∈ s, σ w ≤ σ v

instance (σ : Equiv.Perm W) (s : Finset W) (w : W) : Decidable (First σ s w) := by
  unfold First; infer_instance

/-- the number of orders in which `w` comes first among the words of `s` -/
def firstCount (s : Finset W) (w : W) : ℕ := (univ.filter fun σ : Equiv.Perm W => First σ s w).card

theorem firstCount_eq (s : Finset W) {w w' : W} (hw : w ∈ s) (hw' : w' ∈ s) :
    firstCount s w = firstCount s w' := by
  have mem : ∀ v ∈ s, Equiv.swap w w' v ∈ s := by
    intro v hv
    rcases em (v = w) with h | h
    · subst h; simpa using hw'
    · by_cases h2 : v = w'
      · subst h2; simpa using hw
      · rwa [Equiv.swap_apply_of_ne_of_ne h h2]
  unfold firstCount
  refine card_bij' (fun σ _ => σ * Equiv.swap w w') (fun σ _ => σ * Equiv.swap w w') ?_ ?_ ?_ ?_
  · intro σ hσ
    have h := (mem_filter.1 hσ).2
    refine mem_filter.2 ⟨mem_univ _, fun v hv => ?_⟩
    simpa using h _ (mem v hv)
  · intro σ hσ
    have h := (mem_filter.1 hσ).2
    refine mem_filter.2 ⟨mem_univ _, fun v hv => ?_⟩
    simpa using h _ (mem v hv)
  · intro σ _; simp [mul_assoc]
  · intro σ _; simp [mul_assoc]

/-- each word of `s` comes first with probability exactly `1/|s|` -/
theorem first_prob (s : Finset W) {w : W} (hw : w ∈ s) :
    s.card * firstCount s w = Fintype.card (Equiv.Perm W) := by
  have h1 : ∑ v ∈ s, firstCount s v = s.card * firstCount s w := by
    rw [sum_congr rfl fun v hv => firstCount_eq s hv hw, sum_const, smul_eq_mul]
  rw [← h1]
  unfold firstCount
  rw [← card_biUnion]
  · rw [← card_univ]
    congr 1
    ext σ
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
    obtain ⟨v, hv, hmin⟩ := s.exists_min_image (fun v => σ v) ⟨w, hw⟩
    exact ⟨v, hv, hmin⟩
  · intro v hv v' hv' hne
    refine Finset.disjoint_left.2 fun σ h h' => hne ?_
    have a := (mem_filter.1 h).2 v' hv'
    have b := (mem_filter.1 h').2 v hv
    exact σ.injective (le_antisymm a b)

/-- (S3): among `2u` consecutive starts with distinct words, the one whose word comes first wins on
an interval of `u` starts that has it at one end -/
theorem S3 (word : ℤ → W) (σ : Equiv.Perm W) (a : ℤ) (u : ℕ) (hu : 0 < u) :
    ∃ t, a ≤ t ∧ t < a + 2 * u ∧
      ((t + u ≤ a + 2 * u ∧ ∀ s, t ≤ s → s < t + u → σ (word t) ≤ σ (word s)) ∨
       (a ≤ t - u + 1 ∧ ∀ s, t - u < s → s ≤ t → σ (word t) ≤ σ (word s))) := by
  obtain ⟨t, ht, hmin⟩ := (Ico a (a + 2 * u)).exists_min_image (fun t => σ (word t))
    ⟨a, mem_Ico.2 ⟨le_rfl, by omega⟩⟩
  obtain ⟨h1, h2⟩ := mem_Ico.1 ht
  refine ⟨t, h1, h2, ?_⟩
  by_cases h : t + u ≤ a + 2 * u
  · exact Or.inl ⟨h, fun s hs1 hs2 => hmin s (mem_Ico.2 ⟨by omega, by omega⟩)⟩
  · exact Or.inr ⟨by omega, fun s hs1 hs2 => hmin s (mem_Ico.2 ⟨by omega, by omega⟩)⟩

/-- nonshort starts closer than `u` carry different words of length `4u` -/
theorem words_distinct {α : Type*} (T : ℤ → α) (u t s : ℤ) (hs : 0 < s) (hsu : s < u)
    (heq : ∀ i, 0 ≤ i → i < 4 * u → T (t + i) = T (t + s + i)) :
    ∃ v, 0 < v ∧ v ≤ u ∧ ∀ i, 0 ≤ i → i + v < 4 * u → T (t + i) = T (t + i + v) := by
  refine ⟨s, hs, hsu.le, fun i h0 h1 => ?_⟩
  rw [heq i h0 (by omega)]
  congr 1
  ring

end Attractor
