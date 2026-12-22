import Mathlib
import Attractor.CodeC

/-! # Words with a common suffix have consecutive ranks -/

open Finset

namespace Attractor

theorem cons_le_cons' {α : Type} [LinearOrder α] {a b : α} {l l' : List α} (h : a :: l ≤ b :: l') :
    a < b ∨ a = b ∧ l ≤ l' := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact Or.inl h1
  · subst h1
    refine Or.inr ⟨rfl, ?_⟩
    by_contra hcon
    exact absurd h (not_le.2 (List.Lex.cons (not_le.1 hcon)))
  · exact absurd h (not_le.2 (List.Lex.rel h1))

theorem prefix_convex {α : Type} [LinearOrder α] : ∀ (r A B C : List α), r <+: A → r <+: C →
    A ≤ B → B ≤ C → r <+: B
  | [], _, B, _, _, _, _, _ => List.nil_prefix
  | x :: r, A, B, C, hA, hC, h1, h2 => by
    obtain ⟨A', rfl⟩ := hA
    obtain ⟨C', rfl⟩ := hC
    cases B with
    | nil => exact absurd h1 (by simp)
    | cons b B =>
      simp only [List.cons_append] at h1 h2
      replace h1 := cons_le_cons' h1
      replace h2 := cons_le_cons' h2
      have hb : x = b := by
        rcases h1 with h1 | ⟨h1, -⟩
        · rcases h2 with h2 | ⟨h2, -⟩
          · exact absurd (h1.trans h2) (lt_irrefl _)
          · exact h2.symm
        · exact h1
      subst hb
      have h1' : r ++ A' ≤ B := by
        rcases h1 with h1 | ⟨-, h1⟩
        · exact absurd h1 (lt_irrefl _)
        · exact h1
      have h2' : B ≤ r ++ C' := by
        rcases h2 with h2 | ⟨-, h2⟩
        · exact absurd h2 (lt_irrefl _)
        · exact h2
      exact List.cons_prefix_cons.2 ⟨rfl, prefix_convex r _ B _ (List.prefix_append _ _)
        (List.prefix_append _ _) h1' h2'⟩

theorem suffix_convex {α : Type} [LinearOrder α] {s A B C : List α} (hA : s <:+ A) (hC : s <:+ C)
    (h1 : A.reverse ≤ B.reverse) (h2 : B.reverse ≤ C.reverse) : s <:+ B := by
  rw [← List.reverse_prefix] at hA hC ⊢
  exact prefix_convex _ _ _ _ hA hC h1 h2

section
variable {β γ : Type} [LinearOrder γ]

theorem rk_le_rk {f : β → γ} {s : Finset β} {x y : β} (h : f x ≤ f y) : rk f s x ≤ rk f s y :=
  card_le_card fun _ hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans_le h⟩

theorem rk_surj {f : β → γ} (hf : Function.Injective f) (s : Finset β) {t : ℕ} (ht : t < s.card) :
    ∃ x ∈ s, rk f s x = t := by
  classical
  have h1 : s.image (rk f s) = range s.card := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      exact mem_range.2 (rk_lt_card hx)
    · rw [card_range, card_image_of_injOn fun x hx y hy h => rk_inj hf hx hy h]
  obtain ⟨x, hx, h⟩ := mem_image.1 (h1 ▸ mem_range.2 ht : t ∈ s.image (rk f s))
  exact ⟨x, hx, h⟩

/-- a convex part of an ordered set has consecutive ranks -/
theorem rk_interval {f : β → γ} (hf : Function.Injective f) (s : Finset β) (p : β → Prop)
    [DecidablePred p]
    (hp : ∀ a ∈ s, ∀ y ∈ s, ∀ c ∈ s, p a → p c → f a ≤ f y → f y ≤ f c → p y) :
    ∃ lo, ∀ x ∈ s.filter p, lo ≤ rk f s x ∧ rk f s x < lo + (s.filter p).card := by
  classical
  rcases (s.filter p).eq_empty_or_nonempty with h | h
  · exact ⟨0, fun x hx => absurd hx (by simp [h])⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image _ (rk f s) h
  obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
  refine ⟨rk f s a, fun x hx => ⟨hmin x hx, ?_⟩⟩
  obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
  have sub : Icc (rk f s a) (rk f s x) ⊆ (s.filter p).image (rk f s) := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_Icc.1 ht
    obtain ⟨y, hy, rfl⟩ := rk_surj hf s (h2.trans_lt (rk_lt_card hx1))
    refine mem_image_of_mem _ (mem_filter.2 ⟨hy, hp a ha1 y hy x hx1 ha2 hx2 ?_ ?_⟩)
    · by_contra hcon
      exact absurd h1 (not_le.2 (rk_lt_rk hy (not_le.1 hcon)))
    · by_contra hcon
      exact absurd h2 (not_le.2 (rk_lt_rk hx1 (not_le.1 hcon)))
  have := (card_le_card sub).trans card_image_le
  rw [Nat.card_Icc] at this
  have := hmin x hx
  omega

end

/-- the suffix of a word that starts at `s` -/
theorem W_suffix {α : Type} (T : ℤ → α) (a : ℤ) {m l : ℕ} (hl : l ≤ m) :
    W T (a + (m - l : ℕ)) l <:+ W T a m := by
  refine ⟨W T a (m - l), ?_⟩
  rw [← W_add]; congr 1; omega

theorem suffix_W {α : Type} {T : ℤ → α} {a : ℤ} {m : ℕ} {s : List α} (h : s <:+ W T a m) :
    s = W T (a + m - s.length) s.length := by
  have hl : s.length ≤ m := by simpa using h.length_le
  have h2 := W_suffix T a hl
  have h3 : s <:+ W T (a + (m - s.length : ℕ)) s.length :=
    List.suffix_of_suffix_length_le h h2 (by simp)
  have h4 := h3.eq_of_length (by simp)
  rw [show a + (m:ℤ) - s.length = a + (m - s.length : ℕ) by omega]
  exact h4

end Attractor
