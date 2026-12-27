import Mathlib

/-! Balls, walks and certificates (section 3). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V]

/-- closed-walk formulation: a set is acyclic -/
def Acyc (G : V → V → Prop) (S : Finset V) : Prop :=
  ∀ (n : ℕ) (c : ℕ → V), 0 < n → (∀ i ≤ n, c i ∈ S) → (∀ i < n, G (c i) (c (i+1))) → c n ≠ c 0

/-- every closed walk has length at least `g` -/
def GirthGE (G : V → V → Prop) (g : ℕ) : Prop :=
  ∀ (n : ℕ) (c : ℕ → V), 0 < n → (∀ i < n, G (c i) (c (i+1))) → c n = c 0 → g ≤ n

def adj (G : V → V → Prop) (t : Bool) (u y : V) : Prop := if t then G u y else G y u

noncomputable def ball (G : V → V → Prop) (t : Bool) (R : Finset V) (x : V) : ℕ → Finset V
  | 0 => R.filter (fun y => y = x)
  | n+1 => ball G t R x n ∪ R.filter (fun y => ∃ u ∈ ball G t R x n, adj G t u y)

variable {G : V → V → Prop} {t : Bool} {R S : Finset V} {x y z u : V} {n m : ℕ}

lemma ball_sub : ball G t R x n ⊆ R := by
  induction n with
  | zero => exact filter_subset _ _
  | succ n ih => exact union_subset ih (filter_subset _ _)

lemma ball_mono_succ : ball G t R x n ⊆ ball G t R x (n+1) := subset_union_left

lemma ball_mono (h : n ≤ m) : ball G t R x n ⊆ ball G t R x m := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact ih.trans ball_mono_succ

lemma self_mem (h : x ∈ R) : x ∈ ball G t R x n :=
  ball_mono (Nat.zero_le n) (by simp [ball, h])

lemma step_mem (hu : u ∈ ball G t R x n) (hy : y ∈ R) (h : adj G t u y) : y ∈ ball G t R x (n+1) := by
  simp only [ball, mem_union, mem_filter]; exact Or.inr ⟨hy, u, hu, h⟩

lemma ball_region_mono (h : S ⊆ R) : ball G t S x n ⊆ ball G t R x n := by
  induction n with
  | zero => intro y; simp only [ball, mem_filter]; exact fun hy => ⟨h hy.1, hy.2⟩
  | succ n ih =>
    intro y hy
    simp only [ball, mem_union, mem_filter] at hy ⊢
    rcases hy with hy | ⟨hy, u, hu, ha⟩
    · exact Or.inl (ih hy)
    · exact Or.inr ⟨h hy, u, ih hu, ha⟩

/-- walks of length exactly n, given by a sequence -/
def Walk (G : V → V → Prop) (n : ℕ) (u v : V) : Prop :=
  ∃ c : ℕ → V, c 0 = u ∧ c n = v ∧ ∀ i < n, G (c i) (c (i+1))

lemma Walk.refl (u : V) : Walk G 0 u u := ⟨fun _ => u, rfl, rfl, by simp⟩

lemma Walk.single (h : G u y) : Walk G 1 u y :=
  ⟨fun i => if i = 0 then u else y, by simp, by simp, by intro i hi; interval_cases i; simpa using h⟩

lemma Walk.trans (h₁ : Walk G n x y) (h₂ : Walk G m y z) : Walk G (n+m) x z := by
  obtain ⟨c, c0, cn, hc⟩ := h₁
  obtain ⟨d, d0, dm, hd⟩ := h₂
  refine ⟨fun i => if i ≤ n then c i else d (i-n), by simp [c0], ?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm; simp [cn, ← dm, d0]
    · have : ¬ (n+m ≤ n) := by omega
      simp [this, dm]
  · intro i hi
    by_cases h1 : i+1 ≤ n
    · have : i ≤ n := by omega
      simp only [this, h1, if_true]; exact hc i (by omega)
    · by_cases h2 : i ≤ n
      · have : i = n := by omega
        subst this
        simp only [le_refl, if_true, h1, if_false]
        have := hd 0 (by omega)
        rw [cn, ← d0]; simpa using this
      · simp only [h2, h1, if_false]
        have := hd (i-n) (by omega)
        rwa [show i - n + 1 = i + 1 - n by omega] at this

lemma walk_of_ball_true (h : y ∈ ball G true R x n) : ∃ m ≤ n, Walk G m x y := by
  induction n generalizing y with
  | zero => simp only [ball, mem_filter] at h; exact ⟨0, le_refl _, h.2 ▸ Walk.refl _⟩
  | succ n ih =>
    simp only [ball, mem_union, mem_filter] at h
    rcases h with h | ⟨_, u, hu, ha⟩
    · obtain ⟨m, hm, hw⟩ := ih h; exact ⟨m, by omega, hw⟩
    · obtain ⟨m, hm, hw⟩ := ih hu
      exact ⟨m+1, by omega, hw.trans (Walk.single (by simpa [adj] using ha))⟩

lemma walk_of_ball_false (h : y ∈ ball G false R x n) : ∃ m ≤ n, Walk G m y x := by
  induction n generalizing y with
  | zero => simp only [ball, mem_filter] at h; exact ⟨0, le_refl _, h.2 ▸ Walk.refl _⟩
  | succ n ih =>
    simp only [ball, mem_union, mem_filter] at h
    rcases h with h | ⟨_, u, hu, ha⟩
    · obtain ⟨m, hm, hw⟩ := ih h; exact ⟨m, by omega, hw⟩
    · obtain ⟨m, hm, hw⟩ := ih hu
      exact ⟨1+m, by omega, (Walk.single (by simpa [adj] using ha)).trans hw⟩

/-- decompositions of a region -/
inductive Split (G : V → V → Prop) (Leaf : Finset V → Prop) : Finset V → Finset V → Prop
  | done (R : Finset V) : Leaf R → Split G Leaf R ∅
  | cut (t : Bool) (Q L R₂ D₁ D₂ : Finset V) : Disjoint Q L → Disjoint Q R₂ → Disjoint L R₂ →
      (∀ u ∈ Q, ∀ y ∈ R₂, ¬ adj G t u y) → Split G Leaf Q D₁ → Split G Leaf R₂ D₂ →
      Split G Leaf (Q ∪ L ∪ R₂) (L ∪ D₁ ∪ D₂)

lemma Split.sub {Leaf : Finset V → Prop} {D : Finset V} (h : Split G Leaf R D) : D ⊆ R := by
  induction h with
  | done => exact empty_subset _
  | cut t Q L R₂ D₁ D₂ _ _ _ _ _ _ i1 i2 =>
    intro v hv; simp only [mem_union] at hv ⊢
    rcases hv with (h | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (i1 h))
    · exact Or.inr (i2 h)

lemma Acyc.mono (h : Acyc G R) (hs : S ⊆ R) : Acyc G S :=
  fun n c hn hc ha => h n c hn (fun i hi => hs (hc i hi)) ha

lemma Split.acyc {Leaf : Finset V → Prop} {D : Finset V} (h : Split G Leaf R D)
    (hl : ∀ S, Leaf S → Acyc G S) : Acyc G (R \ D) := by
  induction h with
  | done R h => simpa using hl R h
  | cut t Q L R₂ D₁ D₂ hQL hQR hLR hno _ _ i1 i2 =>
    intro n c hn hc ha heq
    have hcase : ∀ i ≤ n, c i ∈ Q ∨ c i ∈ R₂ := by
      intro i hi; have := hc i hi; simp only [mem_sdiff, mem_union] at this; tauto
    have hD1 : ∀ i ≤ n, c i ∉ D₁ := by
      intro i hi; have := hc i hi; simp only [mem_sdiff, mem_union] at this; tauto
    have hD2 : ∀ i ≤ n, c i ∉ D₂ := by
      intro i hi; have := hc i hi; simp only [mem_sdiff, mem_union] at this; tauto
    have hdis : ∀ v, v ∈ Q → v ∈ R₂ → False := fun v h1 h2 => (disjoint_left.mp hQR) h1 h2
    have key : ∀ A B : Finset V, (∀ v, v ∈ A → v ∈ B → False) → (∀ i ≤ n, c i ∈ A ∨ c i ∈ B) →
        (∀ i < n, c i ∈ A → c (i+1) ∈ A) → (∀ i ≤ n, c i ∈ A) ∨ (∀ i ≤ n, c i ∈ B) := by
      intro A B hAB hc' hst
      by_cases h0 : c 0 ∈ A
      · left; intro i; induction i with
        | zero => intro _; exact h0
        | succ i ih => intro hi; exact hst i (by omega) (ih (by omega))
      · right; intro i hi
        rcases hc' i hi with hA | hB
        · exfalso
          have : ∀ j, i + j ≤ n → c (i+j) ∈ A := by
            intro j; induction j with
            | zero => intro _; exact hA
            | succ j ih => intro hj; exact hst (i+j) (by omega) (ih (by omega))
          have h1 := this (n-i) (by omega)
          rw [show i + (n-i) = n by omega, heq] at h1; exact h0 h1
        · exact hB
    have fin : (∀ i ≤ n, c i ∈ Q) ∨ (∀ i ≤ n, c i ∈ R₂) := by
      cases t with
      | true =>
        refine key Q R₂ hdis hcase ?_
        intro i hi hQ
        rcases hcase (i+1) (by omega) with h | h
        · exact h
        · exact absurd (by simpa [adj] using ha i hi) (hno _ hQ _ h)
      | false =>
        refine (key R₂ Q (fun v a b => hdis v b a) (fun i hi => (hcase i hi).symm) ?_).symm
        intro i hi hR
        rcases hcase (i+1) (by omega) with h | h
        · exact absurd (by simpa [adj] using ha i hi) (hno _ h _ hR)
        · exact h
    rcases fin with h | h
    · exact i1 n c hn (fun i hi => mem_sdiff.mpr ⟨h i hi, hD1 i hi⟩) ha heq
    · exact i2 n c hn (fun i hi => mem_sdiff.mpr ⟨h i hi, hD2 i hi⟩) ha heq

end Decomp
