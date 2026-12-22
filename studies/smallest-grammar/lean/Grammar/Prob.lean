import Mathlib

/-! # Random orders: a fixed sequence of `m` elements is increasing with probability at most `1/m!` -/

open Finset

namespace Grammar

/-- no interior strict local minimum: the first half increases or the last half decreases -/
theorem unimodal (f : ℕ → ℕ) (t m : ℕ) (hm : 2 * m ≤ t + 2) (hne : ∀ i, i + 1 < t → f i ≠ f (i + 1))
    (hmin : ∀ i, i + 2 < t → ¬ (f (i + 1) < f i ∧ f (i + 1) < f (i + 2))) :
    (∀ i, i + 1 < m → f i < f (i + 1)) ∨ (∀ i, t ≤ i + m → i + 1 < t → f (i + 1) < f i) := by
  by_cases h : ∀ i, i + 1 < m → f i < f (i + 1)
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨i₀, h1, h2⟩ := h
  have down : ∀ i, i₀ ≤ i → i + 1 < t → f (i + 1) < f i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro h3; exact lt_of_le_of_ne h2 (hne i₀ h3).symm
    | succ i hi ih =>
      intro h3
      have h4 := ih (by omega)
      have h5 := hmin i (by omega)
      have h6 := hne (i + 1) h3
      rcases lt_trichotomy (f (i + 1 + 1)) (f (i + 1)) with h7 | h7 | h7
      · exact h7
      · exact absurd h7.symm h6
      · exact absurd ⟨h4, h7⟩ h5
  exact fun i hi hi' => down i (by omega) hi'

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

open Classical in
theorem mono_prob (ι : Λ → ℕ) (hι : Function.Injective ι) (m : ℕ) (a : Fin m → Λ) :
    m.factorial * (univ.filter fun σ : Equiv.Perm Λ => StrictMono fun i => ι (σ (a i))).card ≤
      Fintype.card (Equiv.Perm Λ) := by
  by_cases ha : Function.Injective a
  swap
  · have : (univ.filter fun σ : Equiv.Perm Λ => StrictMono fun i => ι (σ (a i))) = ∅ := by
      refine filter_eq_empty_iff.2 fun σ _ h => ha fun i j hij => ?_
      exact h.injective (by simp only [hij])
    rw [this]; simp
  let e : Fin m ↪ Λ := ⟨a, ha⟩
  let E : Equiv.Perm (Fin m) → Finset (Equiv.Perm Λ) := fun τ =>
    univ.filter fun σ => StrictMono fun i => ι (σ (a (τ i)))
  have card_eq : ∀ τ, (E τ).card = (univ.filter fun σ : Equiv.Perm Λ =>
      StrictMono fun i => ι (σ (a i))).card := by
    intro τ
    refine card_bij (fun σ _ => σ * τ.viaEmbedding e) (fun σ hσ => ?_) (fun σ _ σ' _ h => ?_)
      (fun σ hσ => ?_)
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h := (mem_filter.1 hσ).2
      have : (fun i => ι ((σ * τ.viaEmbedding e) (a i))) = fun i => ι (σ (a (τ i))) := by
        funext i
        rw [Equiv.Perm.mul_apply]
        congr 2
        exact Equiv.Perm.viaEmbedding_apply τ e i
      rw [this]; exact h
    · exact mul_right_cancel h
    · refine ⟨σ * (τ.viaEmbedding e)⁻¹, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
      have h := (mem_filter.1 hσ).2
      have : (fun i => ι ((σ * (τ.viaEmbedding e)⁻¹) (a (τ i)))) = fun i => ι (σ (a i)) := by
        funext i
        rw [Equiv.Perm.mul_apply]
        congr 2
        rw [Equiv.Perm.inv_eq_iff_eq]
        exact (Equiv.Perm.viaEmbedding_apply τ e i).symm
      rw [this]; exact h
  have disj : ∀ τ τ', τ ≠ τ' → Disjoint (E τ) (E τ') := by
    intro τ τ' hne
    refine disjoint_left.2 fun σ h h' => hne ?_
    have h1 := (mem_filter.1 h).2
    have h2 := (mem_filter.1 h').2
    have hr : Set.range (fun i => ι (σ (a (τ i)))) = Set.range fun i => ι (σ (a (τ' i))) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨τ'⁻¹ (τ i), by simp⟩
      · rintro ⟨i, rfl⟩; exact ⟨τ⁻¹ (τ' i), by simp⟩
    have h3 := (StrictMono.range_inj h1 h2).1 hr
    ext i
    have h4 := congrFun h3 i
    exact congrArg Fin.val (ha (σ.injective (hι h4)))
  calc m.factorial * (univ.filter fun σ : Equiv.Perm Λ => StrictMono fun i => ι (σ (a i))).card
      = ∑ τ : Equiv.Perm (Fin m), (E τ).card := by
        rw [sum_congr rfl fun τ _ => card_eq τ]
        simp [Fintype.card_perm]
    _ = (univ.biUnion E).card := (card_biUnion fun τ _ τ' _ h => disj τ τ' h).symm
    _ ≤ Fintype.card (Equiv.Perm Λ) := card_le_univ _

/-- decreasing sequences: read backwards -/
theorem anti_prob (ι : Λ → ℕ) (hι : Function.Injective ι) (m : ℕ) (a : Fin m → Λ)
    [DecidablePred fun σ : Equiv.Perm Λ => StrictAnti fun i => ι (σ (a i))] :
    m.factorial * (univ.filter fun σ : Equiv.Perm Λ => StrictAnti fun i => ι (σ (a i))).card ≤
      Fintype.card (Equiv.Perm Λ) := by
  classical
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun σ hσ => ?_))
    (mono_prob ι hι m fun i => a i.rev)
  refine mem_filter.2 ⟨mem_univ _, fun i j hij => ?_⟩
  exact (mem_filter.1 hσ).2 (Fin.rev_lt_rev.2 hij)

end Grammar
