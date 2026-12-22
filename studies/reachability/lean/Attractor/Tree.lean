import Mathlib

/-!
# Section 3.3: quadtrees and octrees as real bit strings

A relation of side `2^r` is a set of words of length `r` over the `c` subcells (`c = 4` or `8`).
For every occupied cell we send a mask of `c` bits. The code of a nonempty set can be parsed from
the front of any longer bit string, so codes can be written one after another.
-/

open Finset

namespace Attractor

variable {c : ℕ}

/-- the part of `D` in the subcell `i` -/
def branch {r : ℕ} (D : Finset (Fin (r + 1) → Fin c)) (i : Fin c) : Finset (Fin r → Fin c) :=
  univ.filter fun f => (Fin.cons i f : Fin (r + 1) → Fin c) ∈ D

theorem branch_ext {r : ℕ} {D D' : Finset (Fin (r + 1) → Fin c)}
    (h : ∀ i, branch D i = branch D' i) : D = D' := by
  ext f
  have h1 := Finset.ext_iff.1 (h (f 0)) (Fin.tail f)
  simpa [branch, Fin.cons_self_tail] using h1

theorem branch_nonempty {r : ℕ} {D : Finset (Fin (r + 1) → Fin c)} (h : D.Nonempty) :
    ∃ i, (branch D i).Nonempty := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f 0, Fin.tail f, by simpa [branch, Fin.cons_self_tail] using hf⟩

/-- the bits of the tree of `D` -/
def enc : (r : ℕ) → Finset (Fin r → Fin c) → List Bool
  | 0, _ => []
  | r + 1, D => List.ofFn (fun i : Fin c => decide (branch D i).Nonempty) ++
      (List.finRange c).flatMap fun i =>
        if (branch D i).Nonempty then enc r (branch D i) else []

/-- the number of occupied cells of side at least two -/
def cells : (r : ℕ) → Finset (Fin r → Fin c) → ℕ
  | 0, _ => 0
  | r + 1, D => 1 + ∑ i, if (branch D i).Nonempty then cells r (branch D i) else 0

/-- `c` bits per occupied cell -/
theorem enc_length : ∀ (r : ℕ) (D : Finset (Fin r → Fin c)), (enc r D).length = c * cells r D
  | 0, _ => by simp [enc, cells]
  | r + 1, D => by
    have h : ∀ l : List (Fin c), (l.flatMap fun i =>
        if (branch D i).Nonempty then enc r (branch D i) else []).length =
        c * (l.map fun i => if (branch D i).Nonempty then cells r (branch D i) else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons, mul_add]
        congr 1
        split_ifs
        · exact enc_length r _
        · simp
    simp only [enc, cells, List.length_append, List.length_ofFn, h, mul_add, mul_one]
    congr 2

/-- the decoder can read the tree from the front of a longer bit string -/
theorem enc_parse : ∀ (r : ℕ) (D D' : Finset (Fin r → Fin c)) (s s' : List Bool),
    D.Nonempty → D'.Nonempty → enc r D ++ s = enc r D' ++ s' → D = D' ∧ s = s'
  | 0, D, D', s, s', h, h', e => by
    refine ⟨?_, by simpa [enc] using e⟩
    obtain ⟨f, hf⟩ := h
    obtain ⟨g, hg⟩ := h'
    ext x
    have h1 : x = f := Subsingleton.elim _ _
    have h2 : x = g := Subsingleton.elim _ _
    constructor
    · intro _; rwa [h2]
    · intro _; rwa [h1]
  | r + 1, D, D', s, s', _, _, e => by
    simp only [enc, List.append_assoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    have hm : ∀ i, (branch D i).Nonempty ↔ (branch D' i).Nonempty := by
      intro i
      have := congrFun (List.ofFn_injective e1) i
      simpa using this
    have key : ∀ (l : List (Fin c)) (t t' : List Bool),
        (l.flatMap fun i => if (branch D i).Nonempty then enc r (branch D i) else []) ++ t =
        (l.flatMap fun i => if (branch D' i).Nonempty then enc r (branch D' i) else []) ++ t' →
        (∀ i ∈ l, branch D i = branch D' i) ∧ t = t' := by
      intro l
      induction l with
      | nil => intro t t' h; exact ⟨by simp, by simpa using h⟩
      | cons i l ih =>
        intro t t' h
        simp only [List.flatMap_cons, List.append_assoc] at h
        by_cases hi : (branch D i).Nonempty
        · have hi' := (hm i).1 hi
          rw [if_pos hi, if_pos hi'] at h
          obtain ⟨h1, h2⟩ := enc_parse r _ _ _ _ hi hi' h
          obtain ⟨h3, h4⟩ := ih _ _ h2
          exact ⟨fun j hj => (List.mem_cons.1 hj).elim (fun e => e ▸ h1) (h3 j), h4⟩
        · have hi' : ¬ (branch D' i).Nonempty := fun h => hi ((hm i).2 h)
          rw [if_neg hi, if_neg hi'] at h
          obtain ⟨h3, h4⟩ := ih _ _ (by simpa using h)
          refine ⟨fun j hj => (List.mem_cons.1 hj).elim (fun e => ?_) (h3 j), h4⟩
          rw [e, Finset.not_nonempty_iff_eq_empty.1 hi, Finset.not_nonempty_iff_eq_empty.1 hi']
    obtain ⟨h1, h2⟩ := key _ _ _ e2
    exact ⟨branch_ext fun i => h1 i (List.mem_finRange i), h2⟩

end Attractor
