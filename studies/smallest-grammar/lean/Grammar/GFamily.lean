import Grammar.GCount
import Grammar.Pieces

/-! # Lemma 2.1: covers of total size `O(g)` -/

open Classical Finset

namespace Grammar

variable {α : Type}

/-- letters of the rules and expansions of the ends of the rules -/
noncomputable def fam (G : Gram α) : Finset (List α) :=
  (G.flatMap fun r => r.map fun e => symbol (values G) e).toFinset ∪
    (G.flatMap fun r => (List.range r.length).map fun j => (r.drop j).flatMap (symbol (values G))).toFinset

theorem fam_card (G : Gram α) : (fam G).card ≤ 2 * size G := by
  refine (card_union_le _ _).trans ?_
  have h1 := List.toFinset_card_le (G.flatMap fun r => r.map fun e => symbol (values G) e)
  have h2 := List.toFinset_card_le (G.flatMap fun r => (List.range r.length).map fun j =>
    (r.drop j).flatMap (symbol (values G)))
  simp only [List.length_flatMap, List.length_map, List.length_range] at h1 h2
  have h3 : size G = (G.map fun a => a.length).sum := rfl
  omega

theorem symbol_ne {G : Gram α} (hG : WF G) : ∀ (i : ℕ) (r : List (α ⊕ ℕ)), G[i]? = some r →
    ∀ e ∈ r, symbol (values G) e ≠ [] := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro r hr e he
    rcases e with a | j
    · simp [symbol]
    · have hj := (hG i r hr).2 j he
      have hl := (List.getElem?_eq_some_iff.1 hr).1
      have hr' : G[j]? = some G[j] := List.getElem?_eq_getElem (by omega)
      rw [symbol_inr hG hr']
      obtain ⟨n1, -⟩ := hG j _ hr'
      obtain ⟨e', l, hel⟩ := List.exists_cons_of_ne_nil n1
      have := ih j hj _ hr' e' (by rw [hel]; simp)
      rw [hel]; intro h; rw [List.flatMap_cons, List.append_eq_nil_iff] at h; exact this h.1

theorem fam_split {G : Gram α} (hG : WF G) : ∀ (i : ℕ) (r : List (α ⊕ ℕ)), G[i]? = some r →
    ∀ j, j < r.length → 2 ≤ ((r.drop j).flatMap (symbol (values G))).length →
    ∃ u v, (r.drop j).flatMap (symbol (values G)) = u ++ v ∧ u ∈ fam G ∧ v ∈ fam G ∧ u ≠ [] ∧ v ≠ [] := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro r hr j hj h2
    have hrG : r ∈ G := List.mem_of_getElem? hr
    have e1 : r.drop j = r[j] :: r.drop (j + 1) := List.drop_eq_getElem_cons hj
    have hx := symbol_ne hG i r hr r[j] (List.getElem_mem hj)
    by_cases hl : j + 1 < r.length
    · refine ⟨symbol (values G) r[j], (r.drop (j + 1)).flatMap (symbol (values G)), by rw [e1]; rfl, ?_, ?_, hx, ?_⟩
      · exact mem_union_left _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨r, hrG, List.mem_map_of_mem (List.getElem_mem hj)⟩))
      · exact mem_union_right _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨r, hrG, List.mem_map.2
          ⟨j + 1, List.mem_range.2 hl, rfl⟩⟩))
      · rw [List.drop_eq_getElem_cons hl]
        have := symbol_ne hG i r hr r[j + 1] (List.getElem_mem hl)
        intro h; rw [List.flatMap_cons, List.append_eq_nil_iff] at h; exact this h.1
    · have e2 : (r.drop j).flatMap (symbol (values G)) = symbol (values G) r[j] := by
        rw [e1, List.drop_eq_nil_of_le (by omega)]; simp
      rw [e2] at h2 ⊢
      rcases hrj : r[j] with a | k
      · rw [hrj] at h2; simp [symbol] at h2
      · have hk := (hG i r hr).2 k (by rw [← hrj]; exact List.getElem_mem hj)
        have hil := (List.getElem?_eq_some_iff.1 hr).1
        have hr' : G[k]? = some G[k] := List.getElem?_eq_getElem (by omega)
        rw [hrj, symbol_inr hG hr'] at h2
        rw [symbol_inr hG hr']
        have := ih k hk _ hr' 0 (List.length_pos_iff.2 (hG k _ hr').1) (by rwa [List.drop_zero])
        rwa [List.drop_zero] at this

/-- a small closed family that contains `T` -/
theorem closed_family {T : List α} (h0 : T ≠ []) : ∃ (V : Finset (List α)) (sp : List α → List α × List α),
    Closed V sp ∧ T ∈ V ∧ (∀ w ∈ V, w <:+: T) ∧ V.card ≤ 2 * smallest T := by
  obtain ⟨G, ⟨hG, hT⟩, hsz⟩ := smallest_spec T h0
  let V := (fam G).filter fun w => w <:+: T
  have hsp : ∀ w : List α, ∃ p : List α × List α, w ∈ V → 2 ≤ w.length →
      w = p.1 ++ p.2 ∧ p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ [] ∧ p.2 ≠ [] := by
    intro w
    by_cases h : w ∈ V ∧ 2 ≤ w.length
    swap
    · exact ⟨([], []), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    obtain ⟨hw, h2⟩ := h
    obtain ⟨hw, hi⟩ := mem_filter.1 hw
    have key : ∃ u v, w = u ++ v ∧ u ∈ fam G ∧ v ∈ fam G ∧ u ≠ [] ∧ v ≠ [] := by
      rcases mem_union.1 hw with h | h
      · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 h)
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
        obtain ⟨i, hi', hir⟩ := List.getElem_of_mem hr
        have hr' : G[i]? = some r := by rw [List.getElem?_eq_getElem hi', hir]
        rcases e with a | k
        · simp [symbol] at h2
        · have hk := (hG i r hr').2 k he
          have hr2 : G[k]? = some G[k] := List.getElem?_eq_getElem (by omega)
          rw [symbol_inr hG hr2] at h2 ⊢
          have := fam_split hG k _ hr2 0 (List.length_pos_iff.2 (hG k _ hr2).1) (by rwa [List.drop_zero])
          rwa [List.drop_zero] at this
      · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 h)
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
        obtain ⟨i, hi', hir⟩ := List.getElem_of_mem hr
        exact fam_split hG i r (by rw [List.getElem?_eq_getElem hi', hir]) j (List.mem_range.1 hj) h2
    obtain ⟨u, v, rfl, b1, b2, b3, b4⟩ := key
    exact ⟨(u, v), fun _ _ => ⟨rfl, mem_filter.2 ⟨b1, (List.prefix_append u v).isInfix.trans hi⟩,
      mem_filter.2 ⟨b2, (List.suffix_append u v).isInfix.trans hi⟩, b3, b4⟩⟩
  choose sp hsp using hsp
  have hTV : T ∈ V := by
    refine mem_filter.2 ⟨mem_union_right _ (List.mem_toFinset.2 (List.mem_flatMap.2 ?_)), List.infix_rfl⟩
    rw [List.getLast?_eq_getElem?, values_length] at hT
    have hl : G.length - 1 < G.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by rw [values_length]; omega)] at hT; cases hT
    have hr : G[G.length - 1]? = some G[G.length - 1] := List.getElem?_eq_getElem hl
    rw [val_eq hG hr] at hT
    exact ⟨_, List.getElem_mem hl, List.mem_map.2 ⟨0, List.mem_range.2 (List.length_pos_iff.2 (hG _ _ hr).1), by
      rw [List.drop_zero]; exact Option.some.inj hT⟩⟩
  refine ⟨V, sp, ⟨hsp⟩, hTV, fun w hw => (mem_filter.1 hw).2, ?_⟩
  have := (card_filter_le (fam G) fun w => w <:+: T).trans (fam_card G)
  rwa [hsz] at this

/-- Lemma 2.1 -/
theorem gcovers {T : List α} (h0 : T ≠ []) (s m : ℕ → ℕ) (hs : ∀ i, 0 < s i) (hsm : ∀ i, s i ≤ m i)
    (hg : ∀ i, 3 * s i ≤ 2 * s (i + 1)) (N A : ℕ)
    (hA : ∀ x, ((range N).filter fun i => s i ≤ x ∧ x ≤ 2 * m i).card ≤ A) :
    ∃ I : ℕ → Finset (List α), (∀ i, Covers T (s i) (m i) (I i)) ∧
      ∑ i ∈ range N, ((I i).card : ℝ) ≤ (10 * A + 12) * smallest T := by
  obtain ⟨V, sp, hc, hTV, hV, hcard⟩ := closed_family h0
  obtain ⟨I, h1, h2⟩ := closed_covers hc hTV hV s m hs hsm hg N A hA
  refine ⟨I, h1, h2.trans ?_⟩
  have h3 : (V.card : ℝ) ≤ 2 * smallest T := by exact_mod_cast hcard
  calc _ ≤ (5 * (A:ℝ) + 6) * (2 * smallest T) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end Grammar
