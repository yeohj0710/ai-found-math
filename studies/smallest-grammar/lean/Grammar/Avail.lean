import Grammar.Measures

/-! # Building one grammar for many strings -/

namespace Grammar
open Finset
variable {α : Type}

theorem values_snoc (G : Gram α) (r : List (α ⊕ ℕ)) :
    values (G ++ [r]) = values G ++ [r.flatMap (symbol (values G))] := by
  simp [values, List.foldl_append]

theorem values_length (G : Gram α) : (values G).length = G.length := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G r ih => rw [values_snoc]; simp [ih]

def WF (G : Gram α) : Prop :=
  ∀ (i : ℕ) (r : List (α ⊕ ℕ)), G[i]? = some r → r ≠ [] ∧ ∀ j : ℕ, Sum.inr j ∈ r → j < i

theorem WF.snoc {G : Gram α} (h : WF G) {r : List (α ⊕ ℕ)} (hr : r ≠ [])
    (hj : ∀ j : ℕ, Sum.inr j ∈ r → j < G.length) : WF (G ++ [r]) := by
  intro i r' hi
  rcases lt_trichotomy i G.length with hl | hl | hl
  · rw [List.getElem?_append_left hl] at hi; exact h i r' hi
  · subst hl; simp at hi; subst hi; exact ⟨hr, hj⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at hi; exact absurd hi (by simp)

theorem size_snoc (G : Gram α) (r : List (α ⊕ ℕ)) : size (G ++ [r]) = size G + r.length := by
  simp [size]

/-- one well-formed grammar of size at most `c` generates every word of `S`, up to single letters -/
def Avail (c : ℕ) (S : Set (List α)) : Prop :=
  ∃ G : Gram α, WF G ∧ size G ≤ c ∧ ∀ w ∈ S, (∃ a, w = [a]) ∨ w ∈ values G

theorem avail_letters : Avail 0 {w : List α | ∃ a, w = [a]} :=
  ⟨[], by intro i r h; simp at h, by simp [size], fun _ h => Or.inl h⟩

theorem Avail.mono {c c' : ℕ} {S S' : Set (List α)} (h : Avail c S) (hc : c ≤ c') (hS : S' ⊆ S) :
    Avail c' S' := by
  obtain ⟨G, h1, h2, h3⟩ := h
  exact ⟨G, h1, h2.trans hc, fun w hw => h3 w (hS hw)⟩

theorem Avail.rule {c : ℕ} {S : Set (List α)} (h : Avail c S) (parts : List (List α))
    (h0 : parts ≠ []) (hp : ∀ p ∈ parts, p ∈ S) :
    ∃ G : Gram α, WF G ∧ size G ≤ c + parts.length ∧
      (∀ w ∈ S, (∃ a, w = [a]) ∨ w ∈ values G) ∧ (values G).getLast? = some parts.flatten := by
  obtain ⟨G, wf, sz, av⟩ := h
  have key : ∀ p : List α, p ∈ S → ∃ x : α ⊕ ℕ, symbol (values G) x = p ∧
      ∀ j, x = Sum.inr j → j < G.length := by
    intro p hpS
    rcases av p hpS with ⟨a, rfl⟩ | hv
    · exact ⟨.inl a, rfl, by simp⟩
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hv
      refine ⟨.inr j, ?_, ?_⟩
      · simp [symbol, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, e]
      · intro j' e'; cases e'; rwa [values_length] at hj
  choose! f hf hf' using key
  refine ⟨G ++ [parts.map f], wf.snoc (by simpa using h0) ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨p, hpp, e⟩ := List.mem_map.1 hj
    exact hf' p (hp p hpp) j e
  · rw [size_snoc]; simp; omega
  · intro w hw
    rcases av w hw with h | h
    · exact Or.inl h
    · right; rw [values_snoc]; exact List.mem_append_left _ h
  · rw [values_snoc, List.getLast?_concat, List.flatMap_map]
    congr 1
    rw [List.flatMap_def]
    congr 1
    conv_rhs => rw [← List.map_id parts]
    exact List.map_congr_left fun p hpp => hf p (hp p hpp)

theorem Avail.add {c : ℕ} {S : Set (List α)} (h : Avail c S) (parts : List (List α))
    (h0 : parts ≠ []) (hp : ∀ p ∈ parts, p ∈ S) :
    Avail (c + parts.length) (insert parts.flatten S) := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h.rule parts h0 hp
  refine ⟨G, h1, h2, fun w hw => ?_⟩
  rcases hw with rfl | hw
  · exact Or.inr (List.mem_of_getLast? h4)
  · exact h3 w hw

/-- a finite family of words, each a concatenation of at most `k w` available words -/
theorem Avail.family {c : ℕ} {S : Set (List α)} (h : Avail c S) (F : Finset (List α))
    (k : List α → ℕ)
    (hF : ∀ w ∈ F, ∃ parts : List (List α), parts ≠ [] ∧ (∀ p ∈ parts, p ∈ S) ∧
      parts.flatten = w ∧ parts.length ≤ k w) :
    Avail (c + ∑ w ∈ F, k w) (S ∪ F) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using h
  | insert w F hw ih =>
    have ih := ih fun v hv => hF v (mem_insert_of_mem hv)
    obtain ⟨parts, h0, hp, rfl, hk⟩ := hF w (mem_insert_self _ _)
    refine (ih.add parts h0 fun p hpp => Or.inl (hp p hpp)).mono ?_ ?_
    · rw [sum_insert hw]; omega
    · intro v hv
      rcases hv with hv | hv
      · exact Or.inr (Or.inl hv)
      · rcases mem_insert.1 (mem_coe.1 hv) with rfl | hv
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hv)

theorem Avail.smallest_le {c : ℕ} {S : Set (List α)} (h : Avail c S) {T : List α} (hT : T ∈ S) :
    smallest T ≤ c + 1 := by
  obtain ⟨G, h1, h2, -, h4⟩ := h.rule [T] (by simp) (by simpa using hT)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h4
  exact (Nat.sInf_le ⟨G, ⟨h1, h4⟩, rfl⟩ : smallest T ≤ size G).trans h2

end Grammar
