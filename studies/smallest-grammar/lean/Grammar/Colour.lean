import Grammar.Greedy

/-! # Orders from two colours

A sequence is `Bad` for the ranks `f` if its first half increases or its last half decreases. With
greedy colours the total weight of the bad sequences is at most the average. -/

open Classical

namespace Grammar

variable {Λ : Type}

/-- half of the length, rounded up -/
def hf (k : ℕ) : ℕ := (k + 1) / 2

def Bad (f : Λ → ℕ) (a : List Λ) : Prop :=
  (a.take (hf a.length)).Pairwise (fun x y => f x < f y) ∨
    (a.drop (a.length - hf a.length)).Pairwise (fun x y => f y < f x)

/-- the clauses "the colours of `a` are `!b` on the first `i` places and `b` afterwards" -/
def pats [DecidableEq Λ] (w : ℕ) (b : Bool) (a : List Λ) : List (ℕ × List (Λ × Bool)) :=
  if a.Nodup then (List.range (a.length + 1)).map fun i =>
    (w, (List.range a.length).flatMap fun t => (a[t]?).toList.map fun x => (x, if i ≤ t then b else !b)) else []

def cls [DecidableEq Λ] (wt : ℕ → ℕ) (seqs : List (List Λ)) : List (ℕ × List (Λ × Bool)) :=
  seqs.flatMap fun a => pats (wt a.length) true (a.take (hf a.length)) ++
    pats (wt a.length) false (a.drop (a.length - hf a.length))

/-- the rank of a label -/
def rk [DecidableEq Λ] (L O : List Λ) (x : Λ) : ℕ := L.idxOf x + if x ∈ O then L.length else 0

variable [DecidableEq Λ]

theorem pat_keys (a : List Λ) (g : ℕ → Bool) :
    ((List.range a.length).flatMap fun t => (a[t]?).toList.map fun x => (x, g t)).map Prod.fst = a := by
  rw [List.map_flatMap]
  simp only [List.map_map, Function.comp_def, List.map_id']
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]; simpa using ih

theorem pat_len (a : List Λ) (g : ℕ → Bool) :
    ((List.range a.length).flatMap fun t => (a[t]?).toList.map fun x => (x, g t)).length = a.length := by
  conv_rhs => rw [← pat_keys a g]
  rw [List.length_map]

theorem pat_mem {a : List Λ} {g : ℕ → Bool} {y : Λ × Bool}
    (h : y ∈ (List.range a.length).flatMap fun t => (a[t]?).toList.map fun x => (x, g t)) :
    ∃ t : ℕ, a[t]? = some y.1 ∧ y.2 = g t := by
  obtain ⟨t, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨x, h1, rfl⟩ := List.mem_map.1 h
  exact ⟨t, by simpa using h1, rfl⟩

/-- a monotone sequence of colours satisfies one of the clauses -/
theorem mono_clause {f : Λ → ℕ} {O : List Λ} {w : ℕ} {b : Bool} {a : List Λ}
    (hf : a.Pairwise fun x y => f x < f y ∨ f y < f x)
    (hO : ∀ t t' : ℕ, t < t' → ∀ x y : Λ, a[t]? = some x → a[t']? = some y → (decide (x ∈ O) = b) → (decide (y ∈ O) = b)) :
    ∃ c ∈ pats w b a, c.1 = w ∧ ∀ y ∈ c.2, (y.1 ∈ O ↔ y.2 = true) := by
  have hn : a.Nodup := hf.imp fun h e => by subst e; omega
  -- the first place with colour `b`
  have hex : ∃ i, i ≤ a.length ∧ (∀ (t : ℕ) (x : Λ), a[t]? = some x → (i ≤ t ↔ decide (x ∈ O) = b)) := by
    by_cases h : ∃ t : ℕ, ∃ x : Λ, a[t]? = some x ∧ decide (x ∈ O) = b
    · refine ⟨Nat.find h, ?_, fun t x hx => ⟨fun h1 => ?_, fun h1 => Nat.find_min' h ⟨x, hx, h1⟩⟩⟩
      · obtain ⟨x, h1, -⟩ := Nat.find_spec h
        exact (List.getElem?_eq_some_iff.1 h1).1.le
      · obtain ⟨y, h2, h3⟩ := Nat.find_spec h
        rcases eq_or_lt_of_le h1 with e | h1
        · rw [e, hx] at h2; obtain rfl := Option.some.inj h2; exact h3
        · exact hO _ _ h1 y x h2 hx h3
    · refine ⟨a.length, le_rfl, fun t x hx => ⟨fun h1 => ?_, fun h1 => absurd ⟨t, x, hx, h1⟩ h⟩⟩
      have := (List.getElem?_eq_some_iff.1 hx).1; omega
  obtain ⟨i, h1, h2⟩ := hex
  refine ⟨_, by unfold pats; rw [if_pos hn]; exact List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le h1)), rfl, ?_⟩
  intro y hy
  obtain ⟨t, h3, h4⟩ := pat_mem hy
  have h5 := h2 t y.1 h3
  rw [h4]
  by_cases h6 : i ≤ t
  · have := h5.1 h6
    rw [if_pos h6, ← this]; simp
  · have : ¬ decide (y.1 ∈ O) = b := fun h => h6 (h5.2 h)
    rw [if_neg h6]
    cases b <;> simp_all

theorem bad_clause {L O : List Λ} {wt : ℕ → ℕ} {a : List Λ} (ha : ∀ x ∈ a, x ∈ L) (hb : Bad (rk L O) a) :
    ∃ c ∈ pats (wt a.length) true (a.take (hf a.length)) ++ pats (wt a.length) false (a.drop (a.length - hf a.length)),
      c.1 = wt a.length ∧ ∀ y ∈ c.2, (y.1 ∈ O ↔ y.2 = true) := by
  have key : ∀ x ∈ a, ∀ y ∈ a, rk L O x < rk L O y → x ∈ O → y ∈ O := by
    intro x hx y hy h h1
    by_contra h2
    have h3 := List.idxOf_lt_length_iff.2 (ha y hy)
    unfold rk at h
    rw [if_pos h1, if_neg h2] at h; omega
  rcases hb with h | h
  · obtain ⟨c, h1, h2⟩ := mono_clause (f := rk L O) (O := O) (w := wt a.length) (b := true) (h.imp fun h => Or.inl h)
      (fun t t' htt x y hx hy hc => by
        have h3 := List.pairwise_iff_getElem.1 h t t' (List.getElem?_eq_some_iff.1 hx).1 (List.getElem?_eq_some_iff.1 hy).1 htt
        rw [(List.getElem?_eq_some_iff.1 hx).2, (List.getElem?_eq_some_iff.1 hy).2] at h3
        exact decide_eq_true (key x (List.mem_of_mem_take (List.mem_of_getElem? hx)) y
          (List.mem_of_mem_take (List.mem_of_getElem? hy)) h3 (of_decide_eq_true hc)))
    exact ⟨c, List.mem_append_left _ h1, h2⟩
  · obtain ⟨c, h1, h2⟩ := mono_clause (f := rk L O) (O := O) (w := wt a.length) (b := false) (h.imp fun h => Or.inr h)
      (fun t t' htt x y hx hy hc => by
        have h3 := List.pairwise_iff_getElem.1 h t t' (List.getElem?_eq_some_iff.1 hx).1 (List.getElem?_eq_some_iff.1 hy).1 htt
        rw [(List.getElem?_eq_some_iff.1 hx).2, (List.getElem?_eq_some_iff.1 hy).2] at h3
        exact decide_eq_false fun h4 => (of_decide_eq_false hc) (key y (List.mem_of_mem_drop (List.mem_of_getElem? hy)) x
          (List.mem_of_mem_drop (List.mem_of_getElem? hx)) h3 h4))
    exact ⟨c, List.mem_append_right _ h1, h2⟩

theorem pats_sum (w M : ℕ) (b : Bool) (a : List Λ) :
    ((pats w b a).map fun c => c.1 * 2 ^ (M - c.2.length)).sum ≤ w * ((a.length + 1) * 2 ^ (M - a.length)) := by
  unfold pats
  split_ifs
  · rw [List.map_map]
    simp only [Function.comp_def, pat_len]
    simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    exact le_of_eq (by ring)
  · simp

theorem hf_le (k : ℕ) (hk : 1 ≤ k) : hf k ≤ k := by unfold hf; omega

/-- the bad sequences weigh at most the average -/
theorem colour_le {pw : List ℕ} {M : ℕ} (hpw : ∀ r, r ≤ M → pw.getD r 0 = 2 ^ (M - r)) {L : List Λ} (hL : L.Nodup)
    {wt : ℕ → ℕ} {seqs : List (List Λ)} (hs : ∀ a ∈ seqs, 1 ≤ a.length ∧ hf a.length ≤ M ∧ ∀ x ∈ a, x ∈ L) :
    ((seqs.filter fun a => Bad (rk L (greedy pw (cls wt seqs) L)) a).map fun a => wt a.length * 2 ^ M).sum ≤
      (seqs.map fun a => wt a.length * (2 * ((hf a.length + 1) * 2 ^ (M - hf a.length)))).sum := by
  have hkeys : ∀ c ∈ cls wt seqs, (c.2.map Prod.fst).Nodup ∧ c.2.length ≤ M ∧ ∀ y ∈ c.2, y.1 ∈ L := by
    intro c hc
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨h1, h2, h3⟩ := hs a ha
    have gen : ∀ (b : Bool) (a' : List Λ), (∀ x ∈ a', x ∈ L) → a'.length ≤ M → c ∈ pats (wt a.length) b a' →
        (c.2.map Prod.fst).Nodup ∧ c.2.length ≤ M ∧ ∀ y ∈ c.2, y.1 ∈ L := by
      intro b a' g1 g2 g3
      unfold pats at g3
      split_ifs at g3 with hn
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 g3
        refine ⟨by rw [pat_keys]; exact hn, by rw [pat_len]; exact g2, fun y hy => ?_⟩
        obtain ⟨t, g4, -⟩ := pat_mem hy
        exact g1 _ (List.mem_of_getElem? g4)
      · simp at g3
    have := hf_le a.length h1
    rcases List.mem_append.1 hc with hc | hc
    · exact gen _ _ (fun x hx => h3 x (List.mem_of_mem_take hx)) (by simp; omega) hc
    · exact gen _ _ (fun x hx => h3 x (List.mem_of_mem_drop hx)) (by simp; omega) hc
  set O := greedy pw (cls wt seqs) L with hO
  have main := greedy_le hpw (fun c hc => ⟨(hkeys c hc).1, (hkeys c hc).2.1⟩) hL (fun c hc => (hkeys c hc).2.2)
  rw [← hO] at main
  refine le_trans ?_ (main.trans ?_)
  · unfold cls
    clear main hkeys hO
    clear_value O
    induction seqs with
    | nil => simp
    | cons a l ih =>
      have ih := ih fun b hb => hs b (List.mem_cons_of_mem _ hb)
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.filter_cons]
      by_cases hb : Bad (rk L O) a
      · rw [if_pos (by simpa using hb), List.map_cons, List.sum_cons]
        obtain ⟨c, c1, c2, c3⟩ := bad_clause (wt := wt) (hs a (by simp)).2.2 hb
        refine Nat.add_le_add ?_ ih
        refine le_trans ?_ (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem c1))
        rw [if_pos c3, c2]
      · rw [if_neg (by simpa using hb)]; omega
  · unfold cls
    clear main hkeys hO
    clear_value O
    induction seqs with
    | nil => simp
    | cons a l ih =>
      have ih := ih fun b hb => hs b (List.mem_cons_of_mem _ hb)
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append]
      refine Nat.add_le_add ?_ ih
      have h1 := pats_sum (wt a.length) M true (a.take (hf a.length))
      have h2 := pats_sum (wt a.length) M false (a.drop (a.length - hf a.length))
      have h3 := hf_le a.length (hs a (by simp)).1
      rw [List.length_take, min_eq_left h3] at h1
      rw [List.length_drop, show a.length - (a.length - hf a.length) = hf a.length by omega] at h2
      calc _ ≤ _ := Nat.add_le_add h1 h2
        _ = _ := by ring

end Grammar
