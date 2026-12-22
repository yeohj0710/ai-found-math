import Mathlib

/-!
# Lemma 4.8, one scale: few long runs touch a position

`F` are half-open intervals `[a, b)` of length at least `4t`, and two different ones never share
`2t` consecutive positions (this is what the overlap rule gives for runs).
-/

open Finset

namespace Attractor

theorem few_touch {t p : ℤ} (F : Finset (ℤ × ℤ))
    (long : ∀ I ∈ F, I.1 + 4 * t ≤ I.2)
    (touch : ∀ I ∈ F, I.1 - 1 ≤ p ∧ p ≤ I.2)
    (sep : ∀ I ∈ F, ∀ J ∈ F, ∀ c, I.1 ≤ c → J.1 ≤ c → c + 2 * t ≤ I.2 → c + 2 * t ≤ J.2 → I = J)
    (ht : 0 < t) : F.card ≤ 3 := by
  let S : Finset ℤ := {p, p + 1, p - 2 * t}
  have pick : ∀ I ∈ F, ∃ c ∈ S, I.1 ≤ c ∧ c + 2 * t ≤ I.2 := by
    intro I hI
    have h1 := long I hI
    obtain ⟨h2, h3⟩ := touch I hI
    by_cases c1 : p < I.1
    · exact ⟨p + 1, by simp [S], by omega, by omega⟩
    · by_cases c2 : p + 2 * t ≤ I.2
      · exact ⟨p, by simp [S], by omega, c2⟩
      · exact ⟨p - 2 * t, by simp [S], by omega, by omega⟩
  choose! c hcS hc1 hc2 using pick
  have hcard : F.card ≤ S.card := by
    refine card_le_card_of_injOn c (fun I hI => hcS I hI) ?_
    intro I hI J hJ h
    have hI' : I ∈ F := hI
    have hJ' : J ∈ F := hJ
    refine sep I hI' J hJ' (c I) (hc1 I hI') ?_ (hc2 I hI') ?_
    · rw [h]; exact hc1 J hJ'
    · rw [h]; exact hc2 J hJ'
  exact hcard.trans card_le_three

end Attractor
