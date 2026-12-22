import Mathlib

/-!
# The target statement (Theorem 4.12)

This file only fixes what has to be proved. `SizeBound` is a definition, not a theorem.
A person should compare it with the paper: Lean cannot do that.
-/

open Finset

namespace Attractor

/-- `p` lies in an occurrence in `T` of the substring `T[a, a+m)` -/
def Covers {n : ℕ} {α : Type*} (T : Fin n → α) (a m : ℕ) (p : Fin n) : Prop :=
  ∃ b : ℕ, b + m ≤ n ∧ b ≤ p ∧ (p : ℕ) < b + m ∧
    ∀ i < m, ∀ (h : a + i < n) (h' : b + i < n), T ⟨a + i, h⟩ = T ⟨b + i, h'⟩

/-- `Γ` is a string attractor of `T` -/
def IsAttractor {n : ℕ} {α : Type*} (T : Fin n → α) (Γ : Finset (Fin n)) : Prop :=
  ∀ a m : ℕ, 0 < m → a + m ≤ n → ∃ p ∈ Γ, Covers T a m p

open Classical in
/-- `μ` is a fractional attractor of `T`: every substring gets mass at least one -/
def IsFractional {n : ℕ} {α : Type*} (T : Fin n → α) (μ : Fin n → ℝ) : Prop :=
  (∀ p, 0 ≤ μ p) ∧
    ∀ a m : ℕ, 0 < m → a + m ≤ n → 1 ≤ ∑ p ∈ univ.filter (fun p => Covers T a m p), μ p

/-- Theorem 4.12: one constant, and for every `n` one lossless code, such that every string over an
alphabet of `n` letters gets `O(γ_f log (n+2))` bits -/
def SizeBound : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ enc : (Fin n → Fin n) → List Bool, Function.Injective enc ∧
    ∀ (T : Fin n → Fin n) (μ : Fin n → ℝ), IsFractional T μ →
      ((enc T).length : ℝ) ≤ C * (∑ p, μ p) * Real.logb 2 (n + 2)

/-- an attractor is a fractional attractor of the same size -/
theorem IsAttractor.fractional {n : ℕ} {α : Type*} {T : Fin n → α} {Γ : Finset (Fin n)}
    (h : IsAttractor T Γ) : IsFractional T (fun p => if p ∈ Γ then 1 else 0) := by
  classical
  refine ⟨fun p => by by_cases hp : p ∈ Γ <;> simp [hp], fun a m hm ham => ?_⟩
  obtain ⟨p, hp, hc⟩ := h a m hm ham
  have := single_le_sum (s := univ.filter fun p => Covers T a m p)
    (f := fun p => if p ∈ Γ then (1:ℝ) else 0)
    (fun q _ => by split_ifs <;> norm_num) (mem_filter.2 ⟨mem_univ p, hc⟩)
  simpa [hp] using this

/-- reachability of `γ`, as it follows from `SizeBound`: `O(|Γ| log n)` bits for every attractor -/
theorem reachable_of_sizeBound (h : SizeBound) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ enc : (Fin n → Fin n) → List Bool, Function.Injective enc ∧
      ∀ (T : Fin n → Fin n) (Γ : Finset (Fin n)), IsAttractor T Γ →
        ((enc T).length : ℝ) ≤ C * Γ.card * Real.logb 2 (n + 2) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨enc, inj, hlen⟩ := hC n hn
  refine ⟨enc, inj, fun T Γ hΓ => ?_⟩
  simpa using hlen T _ hΓ.fractional

end Attractor
