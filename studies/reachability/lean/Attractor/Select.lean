import Mathlib
import Attractor.Lists
import Attractor.Selection
import Attractor.Runs

/-! # Section 2.3 and Lemma 3.2: selection of centers -/

open Finset

namespace Attractor

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α]

/-- words of length at most `K`, padded with `none` -/
def Key (K : ℕ) (α : Type) : Type := Fin K → Option α

noncomputable instance (K : ℕ) : Fintype (Key K α) := inferInstanceAs (Fintype (Fin K → Option α))

noncomputable instance (K : ℕ) : LinearOrder (Key K α) :=
  LinearOrder.lift' (Fintype.equivFin (Key K α)) (Fintype.equivFin (Key K α)).injective

/-- the word of length `4u` at `t` as a key -/
def key (K : ℕ) (T : ℤ → α) (u : ℕ) (t : ℤ) : Key K α :=
  fun i => if (i : ℕ) < 4 * u then some (T (t + (i : ℕ))) else none

theorem key_eq_iff {K u : ℕ} (hK : 4 * u ≤ K) {T T' : ℤ → α} {t t' : ℤ} :
    key K T u t = key K T' u t' ↔ ∀ i : ℕ, i < 4 * u → T (t + i) = T' (t' + i) := by
  constructor
  · intro h i hi
    have := congrFun h ⟨i, by omega⟩
    simpa [key, hi] using this
  · intro h
    funext i
    by_cases hi : (i : ℕ) < 4 * u
    · simp [key, hi, h i hi]
    · simp [key, hi]

/-- `T[t, t+4u)` has a period at most `u` -/
def Short (T : ℤ → α) (u : ℕ) (t : ℤ) : Prop :=
  ∃ v : ℤ, 0 < v ∧ v ≤ u ∧ ∀ x, t ≤ x → x + v < t + 4 * u → T x = T (x + v)

/-- `t` is a transition -/
def Trans (T : ℤ → α) (u : ℕ) (t : ℤ) : Prop := ¬ (Short T u (t - 1) ↔ Short T u t)

variable {K : ℕ}

/-- `t` comes first on the starts in `[lo, hi)`, which are all nonshort -/
def Wins (σ : Equiv.Perm (Key K α)) (T : ℤ → α) (u : ℕ) (t lo hi : ℤ) : Prop :=
  ∀ s, lo ≤ s → s < hi → ¬ Short T u s ∧ σ (key K T u t) ≤ σ (key K T u s)

/-- the center `j`, whose start is `j - 2u` -/
def Cent (σ : Equiv.Perm (Key K α)) (T : ℤ → α) (u : ℕ) (j : ℤ) : Prop :=
  Trans T u (j - 2 * u) ∨ Wins σ T u (j - 2 * u) (j - 2 * u) (j - u) ∨
    Wins σ T u (j - 2 * u) (j - 3 * u + 1) (j - 2 * u + 1)

theorem Short.congr {T T' : ℤ → α} {u : ℕ} {t d : ℤ}
    (h : ∀ x, t ≤ x → x < t + 4 * u → T x = T' (x + d)) : Short T u t ↔ Short T' u (t + d) := by
  constructor
  · rintro ⟨v, h1, h2, h3⟩
    refine ⟨v, h1, h2, fun x hx1 hx2 => ?_⟩
    have a := h (x - d) (by omega) (by omega)
    have b := h (x - d + v) (by omega) (by omega)
    have c := h3 (x - d) (by omega) (by omega)
    rw [show x - d + d = x by omega] at a
    rw [show x - d + v + d = x + v by omega] at b
    rw [← a, ← b, c]
  · rintro ⟨v, h1, h2, h3⟩
    refine ⟨v, h1, h2, fun x hx1 hx2 => ?_⟩
    rw [h x hx1 (by omega), h (x + v) (by omega) (by omega), h3 (x + d) (by omega) (by omega)]
    congr 1; omega

theorem Wins.congr (σ : Equiv.Perm (Key K α)) {T T' : ℤ → α} {u : ℕ} (hK : 4 * u ≤ K)
    {t lo hi d : ℤ} (ht : lo ≤ t) (ht' : t < hi)
    (h : ∀ x, lo ≤ x → x < hi + 4 * u - 1 → T x = T' (x + d))
    (hw : Wins σ T u t lo hi) : Wins σ T' u (t + d) (lo + d) (hi + d) := by
  have hkey : ∀ s, lo ≤ s → s < hi → key K T u s = key K T' u (s + d) := by
    intro s h1 h2
    rw [key_eq_iff hK]
    intro i hi
    rw [h (s + i) (by omega) (by omega)]
    congr 1; omega
  intro s h1 h2
  obtain ⟨a, b⟩ := hw (s - d) (by omega) (by omega)
  have hs : s - d + d = s := by omega
  constructor
  · rw [Short.congr (T' := T') (d := d) (fun x hx1 hx2 => h x (by omega) (by omega)), hs] at a
    exact a
  · rw [hkey t ht ht', hkey (s - d) (by omega) (by omega), hs] at b
    exact b

/-- (S2): being a center depends only on the patch `[j-3u, j+3u)` -/
theorem Cent.congr (σ : Equiv.Perm (Key K α)) {T T' : ℤ → α} {u : ℕ} (hu : 0 < u) (hK : 4 * u ≤ K)
    {j d : ℤ} (h : ∀ x, j - 3 * u ≤ x → x < j + 3 * u → T x = T' (x + d))
    (hc : Cent σ T u j) : Cent σ T' u (j + d) := by
  rcases hc with hc | hc | hc
  · refine Or.inl fun hiff => hc ?_
    have a := Short.congr (T := T) (T' := T') (u := u) (t := j - 2 * u - 1) (d := d)
      fun x h1 h2 => h x (by omega) (by omega)
    have b := Short.congr (T := T) (T' := T') (u := u) (t := j - 2 * u) (d := d)
      fun x h1 h2 => h x (by omega) (by omega)
    rw [a, b, show j - 2 * u - 1 + d = j + d - 2 * u - 1 by ring,
      show j - 2 * u + d = j + d - 2 * u by ring]
    exact hiff
  · refine Or.inr (Or.inl ?_)
    have := Wins.congr σ hK (d := d) le_rfl (by omega) (fun x h1 h2 => h x (by omega) (by omega)) hc
    rwa [show j - 2 * u + d = j + d - 2 * u by ring, show j - u + d = j + d - u by ring] at this
  · refine Or.inr (Or.inr ?_)
    have := Wins.congr σ hK (d := d) (by omega) (by omega)
      (fun x h1 h2 => h x (by omega) (by omega)) hc
    rwa [show j - 2 * u + d = j + d - 2 * u by ring,
      show j - 3 * u + 1 + d = j + d - 3 * u + 1 by ring,
      show j - 2 * u + 1 + d = j + d - 2 * u + 1 by ring] at this

/-- a short window extends to a periodic template -/
theorem Short.template {T : ℤ → α} {u : ℕ} {t : ℤ} (h : Short T u t) :
    ∃ (v : ℤ) (f : ℤ → α), 0 < v ∧ v ≤ u ∧ Function.Periodic f v ∧
      ∀ x, t ≤ x → x < t + 4 * u → T x = f x := by
  obtain ⟨v, h1, h2, h3⟩ := h
  refine ⟨v, fun x => T (t + (x - t) % v), h1, h2, fun x => ?_, ?_⟩
  · show T _ = T _
    rw [show x + v - t = x - t + v by ring, Int.add_emod_right]
  · have key : ∀ q : ℕ, ∀ y, t ≤ y → y + q * v < t + 4 * u → T y = T (y + q * v) := by
      intro q
      induction q with
      | zero => intro y _ _; simp
      | succ q ih =>
        intro y hy1 hy2
        push_cast at hy2 ⊢
        have e : y + (q + 1) * v = y + q * v + v := by ring
        have hqv : 0 ≤ (q:ℤ) * v := by positivity
        rw [e] at hy2 ⊢
        rw [ih y hy1 (by omega)]
        exact h3 _ (by omega) hy2
    intro x hx1 hx2
    have h4 := Int.emod_nonneg (x - t) h1.ne'
    have h5 := Int.emod_add_mul_ediv (x - t) v
    have h6 : 0 ≤ (x - t) / v := Int.ediv_nonneg (by omega) h1.le
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le h6
    rw [hq] at h5
    have h7 : x = t + (x - t) % v + q * v := by linarith [mul_comm v (q:ℤ)]
    show T x = T (t + (x - t) % v)
    rw [key q (t + (x - t) % v) (by omega) (by rw [← h7]; exact hx2), ← h7]

/-- consecutive short starts belong to one run -/
theorem short_run {T : ℤ → α} {u : ℕ} (hu : 0 < u) (t : ℤ) (l : ℕ)
    (h : ∀ s, t ≤ s → s ≤ t + l → Short T u s) :
    ∃ (v : ℤ) (f : ℤ → α), 0 < v ∧ v ≤ u ∧ Function.Periodic f v ∧
      ∀ x, t ≤ x → x < t + l + 4 * u → T x = f x := by
  induction l with
  | zero =>
    obtain ⟨v, f, a, b, c, d⟩ := (h t le_rfl (by omega)).template
    exact ⟨v, f, a, b, c, fun x h1 h2 => d x h1 (by push_cast at h2; omega)⟩
  | succ l ih =>
    obtain ⟨v, f, a, b, c, d⟩ := ih fun s h1 h2 => h s h1 (by push_cast; omega)
    obtain ⟨v', f', a', b', c', d'⟩ := (h (t + l + 1) (by omega) (by push_cast; omega)).template
    have hff : f = f' := by
      refine overlap_rule a a' c c' (t + l + 1) fun x h1 h2 => ?_
      rw [← d x (by omega) (by omega), ← d' x (by omega) (by omega)]
    subst hff
    refine ⟨v, f, a, b, c, fun x h1 h2 => ?_⟩
    push_cast at h2
    by_cases hx : x < t + l + 4 * u
    · exact d x h1 hx
    · exact d' x (by omega) (by omega)

/-- Lemma 3.2: a window without a center in the middle is of the second kind -/
theorem cover (σ : Equiv.Perm (Key K α)) {T : ℤ → α} {u m : ℕ} (hu : 0 < u) (hm : 24 * u ≤ m)
    (a : ℤ) (h : ∀ j, a + 10 * u ≤ j → j ≤ a + m - 4 * u → ¬ Cent σ T u j) :
    RunWindow T u m a := by
  classical
  -- all starts from `a+8u` to `a+m-6u` are short or all are nonshort
  have hno : ∀ t, a + 8 * u ≤ t → t ≤ a + m - 6 * u → ¬ Trans T u t := by
    intro t h1 h2 ht
    refine h (t + 2 * u) (by omega) (by omega) (Or.inl ?_)
    rwa [show t + 2 * (u:ℤ) - 2 * u = t by ring]
  have same : ∀ l : ℕ, a + 8 * u + l ≤ a + m - 6 * u →
      (Short T u (a + 8 * u + l) ↔ Short T u (a + 8 * u)) := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      push_cast at hl
      rw [← ih (by omega)]
      have := not_not.1 (hno (a + 8 * u + (l + 1)) (by omega) (by omega))
      rw [show a + 8 * u + ((l:ℤ) + 1) - 1 = a + 8 * u + l by ring] at this
      push_cast
      exact this.symm
  by_cases hs : Short T u (a + 8 * u)
  · obtain ⟨v, f, p1, p2, p3, p4⟩ := short_run hu (a + 8 * u) (m - 14 * u) (T := T) (by
      intro s h1 h2
      obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
      have := (same l (by omega)).2 hs
      rwa [show a + 8 * u + (l:ℤ) = s by omega] at this)
    exact ⟨v, f, p1, p2, p3, fun x h1 h2 => p4 x h1 (by omega)⟩
  · exfalso
    have nons : ∀ s, a + 8 * u ≤ s → s ≤ a + m - 6 * u → ¬ Short T u s := by
      intro s h1 h2 h3
      obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
      refine hs ((same l (by omega)).1 ?_)
      rwa [show a + 8 * u + (l:ℤ) = s by omega]
    obtain ⟨t, h1, h2, h3⟩ := S3 (key K T u) σ (a + 8 * u) u hu
    refine h (t + 2 * u) (by omega) (by omega) (Or.inr ?_)
    rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · refine Or.inl fun s hs1 hs2 => ⟨nons s (by omega) (by omega), ?_⟩
      rw [show t + 2 * (u:ℤ) - 2 * u = t by ring]
      exact h5 s (by omega) (by omega)
    · refine Or.inr fun s hs1 hs2 => ⟨nons s (by omega) (by omega), ?_⟩
      rw [show t + 2 * (u:ℤ) - 2 * u = t by ring]
      exact h5 s (by omega) (by omega)

end Attractor
