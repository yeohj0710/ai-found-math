import Mathlib

/-!
# Lemma 2.2 (overlap rule) and the part of Lemma 2.3 about two runs
-/

namespace Attractor

variable {α : Type*}

theorem periodic_reduce {f : ℤ → α} {v : ℤ} (hf : Function.Periodic f v) (a x : ℤ) :
    f x = f (a + (x - a) % v) := by
  have h := (hf.int_mul ((x - a) / v)) (a + (x - a) % v)
  rw [← h]
  congr 1
  have := Int.emod_add_mul_ediv (x - a) v
  push_cast
  linarith [mul_comm v ((x - a) / v)]

/-- Lemma 2.2: two templates that agree on `v + w` consecutive positions are equal -/
theorem overlap_rule {f g : ℤ → α} {v w : ℤ} (hv : 0 < v) (hw : 0 < w)
    (hf : Function.Periodic f v) (hg : Function.Periodic g w) (a : ℤ)
    (h : ∀ x, a ≤ x → x < a + v + w → f x = g x) : f = g := by
  have hfw : Function.Periodic f w := by
    intro x
    have e1 := periodic_reduce hf a x
    have e2 : f (x + w) = f (a + (x - a) % v + w) := by
      have hs : Function.Periodic (fun y => f (y + w)) v := by
        intro y
        have := hf (y + w)
        simpa [add_right_comm] using this
      exact periodic_reduce hs a x
    have h0 := Int.emod_nonneg (x - a) hv.ne'
    have h1 := Int.emod_lt_of_pos (x - a) hv
    rw [e1, e2, h _ (by omega) (by omega), h _ (by omega) (by omega)]
    exact hg _
  funext x
  have h0 := Int.emod_nonneg (x - a) hw.ne'
  have h1 := Int.emod_lt_of_pos (x - a) hw
  rw [periodic_reduce hfw a x, periodic_reduce hg a x]
  exact h _ (by omega) (by omega)

/-- `[a,b)` is a run at scale `u` with template `f`: `T` agrees with `f` there and the interval
cannot be extended -/
structure IsRun (T : ℤ → α) (u a b : ℤ) (f : ℤ → α) (v : ℤ) : Prop where
  pos : 0 < v
  le : v ≤ u
  long : a + 4 * u ≤ b
  per : Function.Periodic f v
  agree : ∀ x, a ≤ x → x < b → T x = f x
  left : T (a - 1) ≠ f (a - 1)
  right : T b ≠ f b

/-- Lemma 2.3, first part: two finite runs that share `2u` positions coincide -/
theorem runs_overlap {T : ℤ → α} {u a b a' b' v v' : ℤ} {f f' : ℤ → α}
    (h : IsRun T u a b f v) (h' : IsRun T u a' b' f' v')
    (c : ℤ) (h1 : a ≤ c) (h2 : a' ≤ c) (h3 : c + 2 * u ≤ b) (h4 : c + 2 * u ≤ b') :
    a = a' ∧ b = b' ∧ f = f' := by
  have hu := h.le
  have hu' := h'.le
  have p := h.pos
  have p' := h'.pos
  have hff : f = f' := by
    refine overlap_rule h.pos h'.pos h.per h'.per c fun x hx1 hx2 => ?_
    rw [← h.agree x (by omega) (by omega), ← h'.agree x (by omega) (by omega)]
  subst hff
  refine ⟨?_, ?_, rfl⟩
  · rcases lt_trichotomy a a' with hlt | heq | hgt
    · exact absurd (h.agree (a' - 1) (by omega) (by omega)) h'.left
    · exact heq
    · exact absurd (h'.agree (a - 1) (by omega) (by omega)) h.left
  · rcases lt_trichotomy b b' with hlt | heq | hgt
    · exact absurd (h'.agree b (by omega) (by omega)) h.right
    · exact heq
    · exact absurd (h.agree b' (by omega) (by omega)) h'.right

/-- Lemma 2.3, second part: left ends of different finite runs differ by more than `2u` -/
theorem left_ends_far {T : ℤ → α} {u a b a' b' v v' : ℤ} {f f' : ℤ → α}
    (h : IsRun T u a b f v) (h' : IsRun T u a' b' f' v') (hne : a ≠ a') : 2 * u < |a - a'| := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := abs_le.1 hcon
  have l1 := h.long
  have l2 := h'.long
  rcases le_total a a' with hle | hle
  · exact hne (runs_overlap h h' a' hle le_rfl (by omega) (by omega)).1
  · exact hne (runs_overlap h h' a le_rfl hle (by omega) (by omega)).1

end Attractor
