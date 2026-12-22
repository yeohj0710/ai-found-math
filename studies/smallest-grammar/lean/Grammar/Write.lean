import Grammar.Final

/-! # A growing grammar and the cost of a list of commands -/

open Classical

namespace Grammar

/-- words with their rules, in order -/
abbrev St := List (List ℕ × List (ℕ ⊕ ℕ))

/-- available words: letters and generated words -/
def Av (S : St) : Set (List ℕ) := {w | w.length = 1 ∨ w ∈ S.map Prod.fst}

def sz (S : St) : ℕ := (S.map fun x => x.2.length).sum

def symOf (S : St) (u : List ℕ) : ℕ ⊕ ℕ := if u.length = 1 then .inl (u.headD 0) else .inr ((S.map Prod.fst).idxOf u)

/-- the shorter list -/
def shorter {σ : Type} (d : List σ) (l : List (List σ)) : List σ :=
  l.foldl (fun s x => if x.length < s.length then x else s) d

theorem shorter_mem {σ : Type} (l : List (List σ)) (d : List σ) : shorter d l = d ∨ shorter d l ∈ l := by
  induction l generalizing d with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    unfold shorter at ih ⊢
    rw [List.foldl_cons]
    rcases ih (if x.length < d.length then x else d) with h | h
    · rw [h]; split_ifs
      · exact Or.inr (by simp)
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem shorter_le {σ : Type} (l : List (List σ)) (d : List σ) : (shorter d l).length ≤ d.length ∧
    ∀ x ∈ l, (shorter d l).length ≤ x.length := by
  induction l generalizing d with
  | nil => exact ⟨le_rfl, by simp⟩
  | cons x l ih =>
    unfold shorter at ih ⊢
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (if x.length < d.length then x else d)
    have h3 : (if x.length < d.length then x else d).length ≤ d.length ∧
        (if x.length < d.length then x else d).length ≤ x.length := by split_ifs <;> omega
    refine ⟨h1.trans h3.1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1.trans h3.2
    · exact h2 y hy

/-- the part `[i, j)` -/
def seg (w : List ℕ) (i j : ℕ) : List ℕ := (w.drop i).take (j - i)

def isAv (S : St) (u : List ℕ) : Bool := decide (u.length = 1) || decide (u ∈ S.map Prod.fst)

theorem isAv_iff {S : St} {u : List ℕ} : isAv S u = true ↔ u ∈ Av S := by simp [isAv, Av]

/-- the next entry of the table of best factorizations of prefixes -/
def ent (S : St) (w : List ℕ) (tab : List (List (ℕ ⊕ ℕ))) (i : ℕ) : List (ℕ ⊕ ℕ) :=
  shorter (tab.getD i [] ++ [symOf S (seg w i (i + 1))])
    ((List.range i).flatMap fun j => if isAv S (seg w j (i + 1)) then [tab.getD j [] ++ [symOf S (seg w j (i + 1))]] else [])

def btab (S : St) (w : List ℕ) (k : ℕ) : List (List (ℕ ⊕ ℕ)) :=
  (List.range k).foldl (fun tab i => tab ++ [ent S w tab i]) [[]]

/-- a factorization into the fewest available words -/
def best (S : St) (w : List ℕ) : List (ℕ ⊕ ℕ) := (btab S w w.length).getD w.length []

theorem btab_succ (S : St) (w : List ℕ) (k : ℕ) : btab S w (k + 1) = btab S w k ++ [ent S w (btab S w k) k] := by
  unfold btab; rw [List.range_succ, List.foldl_append]; rfl

theorem btab_length (S : St) (w : List ℕ) (k : ℕ) : (btab S w k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [btab_succ]; simp [ih]

theorem btab_get (S : St) (w : List ℕ) {i k : ℕ} (h : i ≤ k) : (btab S w k).getD i [] = (btab S w i).getD i [] := by
  induction k with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ k ih =>
    rcases Nat.lt_or_ge k i with h1 | h1
    · obtain rfl : i = k + 1 := by omega
      rfl
    · rw [btab_succ, List.getD_append _ _ _ _ (by rw [btab_length]; omega), ih h1]

/-- entry `i` -/
def bt (S : St) (w : List ℕ) (i : ℕ) : List (ℕ ⊕ ℕ) := (btab S w i).getD i []

theorem bt_zero (S : St) (w : List ℕ) : bt S w 0 = [] := rfl

theorem bt_succ (S : St) (w : List ℕ) (i : ℕ) : bt S w (i + 1) =
    shorter (bt S w i ++ [symOf S (seg w i (i + 1))]) ((List.range i).flatMap fun j =>
      if isAv S (seg w j (i + 1)) then [bt S w j ++ [symOf S (seg w j (i + 1))]] else []) := by
  have h1 : bt S w (i + 1) = ent S w (btab S w i) i := by
    unfold bt; rw [btab_succ, List.getD_append_right _ _ _ _ (by rw [btab_length]), btab_length]; simp
  rw [h1]; unfold ent
  congr 1
  refine List.flatMap_congr fun j hj => ?_
  rw [btab_get S w (List.mem_range.1 hj).le]; rfl

/-- the word of a symbol -/
def symW (S : St) : ℕ ⊕ ℕ → List ℕ
  | .inl a => [a]
  | .inr j => (S.map Prod.fst).getD j []

theorem symOf_spec {S : St} {u : List ℕ} (h : u ∈ Av S) : symW S (symOf S u) = u ∧
    ∀ j, symOf S u = .inr j → j < S.length := by
  unfold symOf
  split_ifs with h1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
    exact ⟨rfl, fun j hj => by cases hj⟩
  · have h2 := h.resolve_left h1
    have h3 := List.idxOf_lt_length_iff.2 h2
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [symW]
      rw [List.getD_eq_getElem _ _ h3]; exact List.getElem_idxOf h3
    · cases hj; simpa using h3

theorem seg_split {w : List ℕ} {j i : ℕ} (h : j ≤ i) : w.take i = w.take j ++ seg w j i := by
  unfold seg
  conv_lhs => rw [show i = j + (i - j) by omega, List.take_add]

theorem bt_spec (S : St) (w : List ℕ) : ∀ i, i ≤ w.length → (bt S w i).flatMap (symW S) = w.take i ∧
    (∀ j, Sum.inr j ∈ bt S w i → j < S.length) ∧ (0 < i → bt S w i ≠ []) ∧
    ∀ parts : List (List ℕ), (∀ p ∈ parts, p ∈ Av S) → parts.flatten = w.take i → (bt S w i).length ≤ parts.length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | i
    · exact ⟨by simp [bt_zero], by simp [bt_zero], fun h => absurd h (by omega), fun _ _ _ => by simp [bt_zero]⟩
    have one : seg w i (i + 1) ∈ Av S := Or.inl (by unfold seg; simp; omega)
    -- every candidate is a factorization
    have cand : ∀ c, (∃ j, j ≤ i ∧ seg w j (i + 1) ∈ Av S ∧ c = bt S w j ++ [symOf S (seg w j (i + 1))]) →
        c.flatMap (symW S) = w.take (i + 1) ∧ (∀ j, Sum.inr j ∈ c → j < S.length) ∧ c ≠ [] := by
      rintro c ⟨j, hj, h1, rfl⟩
      obtain ⟨a1, a2, -, -⟩ := ih j (by omega) (by omega)
      obtain ⟨b1, b2⟩ := symOf_spec h1
      refine ⟨by rw [List.flatMap_append, a1, seg_split (show j ≤ i + 1 by omega)]; simp [b1], fun j' h => ?_, by simp⟩
      rcases List.mem_append.1 h with h | h
      · exact a2 j' h
      · exact b2 j' (List.mem_singleton.1 h).symm
    set l := (List.range i).flatMap fun j => if isAv S (seg w j (i + 1)) then [bt S w j ++ [symOf S (seg w j (i + 1))]] else [] with hl
    have hlm : ∀ c, c ∈ l ↔ ∃ j, j < i ∧ seg w j (i + 1) ∈ Av S ∧ c = bt S w j ++ [symOf S (seg w j (i + 1))] := by
      intro c
      rw [hl, List.mem_flatMap]
      constructor
      · rintro ⟨j, h1, h2⟩
        split_ifs at h2 with h3
        · exact ⟨j, List.mem_range.1 h1, isAv_iff.1 h3, List.mem_singleton.1 h2⟩
        · simp at h2
      · rintro ⟨j, h1, h2, rfl⟩
        exact ⟨j, List.mem_range.2 h1, by rw [if_pos (isAv_iff.2 h2)]; simp⟩
    rw [bt_succ, ← hl]
    have hm := cand (shorter (bt S w i ++ [symOf S (seg w i (i + 1))]) l) (by
      rcases shorter_mem l (bt S w i ++ [symOf S (seg w i (i + 1))]) with h | h
      · exact ⟨i, le_rfl, one, h⟩
      · obtain ⟨j, h1, h2, h3⟩ := (hlm _).1 h; exact ⟨j, h1.le, h2, h3⟩)
    refine ⟨hm.1, hm.2.1, fun _ => hm.2.2, ?_⟩
    obtain ⟨m1, m2⟩ := shorter_le l (bt S w i ++ [symOf S (seg w i (i + 1))])
    intro parts
    -- drop empty words at the end
    induction parts using List.reverseRecOn with
    | nil => intro _ h; have := congrArg List.length h; simp at this; omega
    | append_singleton parts p ihp =>
      intro hp e
      rw [List.flatten_append] at e
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at e
      by_cases hp0 : p = []
      · subst hp0
        rw [List.append_nil] at e
        have := ihp (fun q hq => hp q (List.mem_append_left _ hq)) e
        simp; omega
      have hpl := List.length_pos_iff.2 hp0
      have hle := congrArg List.length e
      simp only [List.length_append, List.length_take, min_eq_left hi] at hle
      set j := parts.flatten.length with hj
      have hji : j ≤ i := by omega
      have e1 : parts.flatten = w.take j := by
        have := congrArg (List.take j) e
        rw [List.take_append_of_le_length hj.le, List.take_of_length_le hj.ge, List.take_take, min_eq_left (by omega)] at this
        exact this
      have e2 : p = seg w j (i + 1) := by
        rw [e1, seg_split (show j ≤ i + 1 by omega)] at e
        exact List.append_cancel_left e
      have h1 := (ih j (by omega) (by omega)).2.2.2 parts (fun q hq => hp q (List.mem_append_left _ hq)) e1
      have h2 : seg w j (i + 1) ∈ Av S := by rw [← e2]; exact hp p (by simp)
      rcases eq_or_lt_of_le hji with h3 | h3
      · rw [h3] at h1
        simp only [List.length_append, List.length_singleton] at m1 ⊢; omega
      · have := m2 _ ((hlm _).2 ⟨j, h3, h2, rfl⟩)
        simp only [List.length_append, List.length_singleton] at this ⊢; omega

theorem best_eq (S : St) (w : List ℕ) : best S w = bt S w w.length := rfl

/-! ## Commands -/

def wr (S : St) (w : List ℕ) : St := if isAv S w then S else S ++ [(w, best S w)]

def cmd (C0 : ℕ) (S : St) (c : List ℕ × List (List ℕ)) : St :=
  wr (if (best S c.1).length ≤ C0 then S else c.2.foldl wr S) c.1

/-- the state is a grammar that generates its words -/
def Ok (S : St) : Prop := ∀ (i : ℕ) (x : List ℕ × List (ℕ ⊕ ℕ)), S[i]? = some x →
  x.2 ≠ [] ∧ (∀ j, Sum.inr j ∈ x.2 → j < i) ∧ x.2.flatMap (symW S) = x.1

theorem best_le {S : St} {w : List ℕ} {k : ℕ} (h : Parts.Made (Av S) k w) : (best S w).length ≤ k := by
  obtain ⟨parts, -, h2, h3, h4⟩ := h
  exact ((bt_spec S w w.length le_rfl).2.2.2 parts h2 (by rw [h3, List.take_length])).trans h4

theorem best_spec (S : St) {w : List ℕ} (hw : w ≠ []) : (best S w).flatMap (symW S) = w ∧
    (∀ j, Sum.inr j ∈ best S w → j < S.length) ∧ best S w ≠ [] := by
  obtain ⟨h1, h2, h3, -⟩ := bt_spec S w w.length le_rfl
  exact ⟨by rw [best_eq, h1, List.take_length], h2, h3 (List.length_pos_iff.2 hw)⟩

theorem best_made {S : St} {w : List ℕ} (hw : w ≠ []) : Parts.Made (Av S) (best S w).length w := by
  obtain ⟨h1, h2, h3⟩ := best_spec S hw
  refine ⟨(best S w).map (symW S), by simpa using h3, fun p hp => ?_, by rw [← List.flatMap_def]; exact h1, by simp⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  rcases e with a | j
  · exact Or.inl rfl
  · right
    have := h2 j he
    simp only [symW]
    rw [List.getD_eq_getElem _ _ (by simpa using this)]
    exact List.getElem_mem _

theorem wr_of_mem {S : St} {w : List ℕ} (h : w ∈ Av S) : wr S w = S := by
  unfold wr; rw [if_pos (isAv_iff.2 h)]

theorem wr_av (S : St) (w : List ℕ) : Av (wr S w) = Av S ∪ {w} := by
  unfold wr
  split_ifs with h
  · rw [isAv_iff] at h; ext u; simp only [Set.mem_union, Set.mem_singleton_iff]
    exact ⟨Or.inl, fun h' => h'.elim id fun e => e ▸ h⟩
  · ext u; simp only [Av, List.map_append, List.mem_append, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff,
      List.map_cons, List.map_nil, List.mem_singleton, or_assoc]

theorem wr_sz {S : St} {w : List ℕ} {k : ℕ} (h : Parts.Made (Av S) k w) :
    sz (wr S w) ≤ sz S + if w ∈ Av S then 0 else k := by
  unfold wr
  by_cases h1 : w ∈ Av S
  · rw [if_pos (isAv_iff.2 h1)]; omega
  · rw [if_neg (fun h' => h1 (isAv_iff.1 h')), if_neg h1]
    have := best_le h
    simp only [sz, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem wrs_av (ps : List (List ℕ)) (S : St) : Av (ps.foldl wr S) = Av S ∪ {w | w ∈ ps} := by
  induction ps generalizing S with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, wr_av]
    ext u; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, List.mem_cons, or_assoc]

theorem wrs_sz {ps : List (List ℕ)} {S : St} {R : ℕ} (h : ∀ p ∈ ps, Parts.Made (Av S) R p) :
    sz (ps.foldl wr S) ≤ sz S + ps.length * R := by
  induction ps generalizing S with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons]
    have h1 := wr_sz (h p (by simp))
    have h2 := ih (S := wr S p) fun q hq => (h q (List.mem_cons_of_mem _ hq)).mono
      (by rw [wr_av]; exact Set.subset_union_left) le_rfl
    simp only [List.length_cons, Nat.succ_mul]
    have : (if p ∈ Av S then 0 else R) ≤ R := by split_ifs <;> omega
    omega

/-- what the analysis has to provide for a command -/
def Good (C0 : ℕ) (κ : List ℕ → ℕ) (LL : Finset (List ℕ)) (R N : ℕ) (A : Set (List ℕ))
    (c : List ℕ × List (List ℕ)) : Prop :=
  c.1 ∈ A ∨ (c.2 = [] ∧ Parts.Made A (κ c.1) c.1) ∨
  (C0 ≤ κ c.1 ∧ c.1 ∈ c.2 ∧ c.2.length ≤ N ∧ (∀ p ∈ c.2, Parts.Made A R p) ∧
    ∃ Z : Finset (List ℕ), Z ⊆ LL ∧ (∀ z ∈ Z, z ∈ c.2) ∧ Parts.Made (A ∪ Z) C0 c.1)

theorem cmd_av (C0 : ℕ) (S : St) (c : List ℕ × List (List ℕ)) : Av S ⊆ Av (cmd C0 S c) ∧ c.1 ∈ Av (cmd C0 S c) := by
  unfold cmd
  rw [wr_av]
  refine ⟨fun u hu => Or.inl ?_, Or.inr rfl⟩
  split_ifs
  · exact hu
  · rw [wrs_av]; exact Or.inl hu

open Finset in
theorem cmd_cost {C0 : ℕ} (hC0 : 1 ≤ C0) {κ : List ℕ → ℕ} {LL : Finset (List ℕ)} {R N : ℕ} {S : St}
    {c : List ℕ × List (List ℕ)} (h : Good C0 κ LL R N (Av S) c) :
    sz (cmd C0 S c) + (LL.filter fun z => z ∉ Av (cmd C0 S c)).card * (N * R) ≤
      sz S + (LL.filter fun z => z ∉ Av S).card * (N * R) + if c.1 ∈ Av S then 0 else κ c.1 := by
  have hmono : (LL.filter fun z => z ∉ Av (cmd C0 S c)).card ≤ (LL.filter fun z => z ∉ Av S).card :=
    card_le_card fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, fun h' => (mem_filter.1 hz).2 ((cmd_av C0 S c).1 h')⟩
  have hm2 := Nat.mul_le_mul_right (N * R) hmono
  rcases h with h0 | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, Z, h5, h6, h7⟩
  · have : cmd C0 S c = S := by
      unfold cmd
      rw [if_pos ((best_le (Parts.Made.one h0)).trans hC0), wr_of_mem h0]
    rw [this]; omega
  · have : cmd C0 S c = wr S c.1 := by unfold cmd; rw [h1]; simp
    rw [this] at hm2 ⊢
    have := wr_sz h2; omega
  · by_cases hb : (best S c.1).length ≤ C0
    · have e : cmd C0 S c = wr S c.1 := by unfold cmd; rw [if_pos hb]
      rw [e] at hm2 ⊢
      by_cases ha : c.1 ∈ Av S
      · have : wr S c.1 = S := by unfold wr; rw [if_pos (isAv_iff.2 ha)]
        rw [this]; omega
      · have h8 : sz (wr S c.1) ≤ sz S + (best S c.1).length := by
          unfold wr; split_ifs
          · omega
          · simp only [sz, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
        rw [if_neg ha]; omega
    · -- a failure makes a new listed part available
      have e : cmd C0 S c = wr (c.2.foldl wr S) c.1 := by unfold cmd; rw [if_neg hb]
      have ha : c.1 ∈ Av (c.2.foldl wr S) := by rw [wrs_av]; exact Or.inr h2
      have e2 : cmd C0 S c = c.2.foldl wr S := by rw [e]; exact wr_of_mem ha
      have hz : ∃ z ∈ Z, z ∉ Av S := by
        by_contra hcon
        push Not at hcon
        exact hb (best_le (h7.mono (Set.union_subset subset_rfl fun z hz => hcon z hz) le_rfl))
      obtain ⟨z, hz1, hz2⟩ := hz
      have h8 : (LL.filter fun z => z ∉ Av (cmd C0 S c)).card + 1 ≤ (LL.filter fun z => z ∉ Av S).card := by
        refine card_lt_card ⟨fun u hu => mem_filter.2 ⟨(mem_filter.1 hu).1, fun h' =>
          (mem_filter.1 hu).2 ((cmd_av C0 S c).1 h')⟩, fun hsub => ?_⟩
        have := (mem_filter.1 (hsub (mem_filter.2 ⟨h5 hz1, hz2⟩))).2
        rw [e2, wrs_av] at this
        exact this (Or.inr (h6 z hz1))
      have h9 := Nat.mul_le_mul_right (N * R) h8
      have h10 := wrs_sz h4
      have h11 : c.2.length * R ≤ N * R := Nat.mul_le_mul_right _ h3
      rw [Nat.add_mul, one_mul] at h9
      rw [e2] at h9 ⊢
      omega

def run (C0 : ℕ) (L : List (List ℕ × List (List ℕ))) (S : St) : St := L.foldl (cmd C0) S

theorem run_av (C0 : ℕ) (L : List (List ℕ × List (List ℕ))) (S : St) :
    Av S ⊆ Av (run C0 L S) ∧ ∀ c ∈ L, c.1 ∈ Av (run C0 L S) := by
  induction L generalizing S with
  | nil => exact ⟨subset_rfl, by simp⟩
  | cons c L ih =>
    obtain ⟨h1, h2⟩ := ih (cmd C0 S c)
    obtain ⟨h3, h4⟩ := cmd_av C0 S c
    refine ⟨h3.trans h1, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h1 h4
    · exact h2 d hd

theorem Good.mono {C0 : ℕ} {κ : List ℕ → ℕ} {LL : Finset (List ℕ)} {R N : ℕ} {A A' : Set (List ℕ)}
    {c : List ℕ × List (List ℕ)} (h : Good C0 κ LL R N A c) (hA : A ⊆ A') : Good C0 κ LL R N A' c := by
  rcases h with h0 | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, Z, h5, h6, h7⟩
  · exact Or.inl (hA h0)
  · exact Or.inr (Or.inl ⟨h1, h2.mono hA le_rfl⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h3, fun p hp => (h4 p hp).mono hA le_rfl, Z, h5, h6,
      h7.mono (Set.union_subset_union_left _ hA) le_rfl⟩)

/-- every command is good when the words of the earlier ones are available -/
def GoodL (C0 : ℕ) (κ : List ℕ → ℕ) (LL : Finset (List ℕ)) (R N : ℕ) :
    Set (List ℕ) → List (List ℕ × List (List ℕ)) → Prop
  | _, [] => True
  | A, c :: L => Good C0 κ LL R N A c ∧ GoodL C0 κ LL R N (A ∪ {c.1}) L

section
variable {C0 : ℕ} {κ : List ℕ → ℕ} {LL : Finset (List ℕ)} {R N : ℕ}

theorem GoodL.mono {L : List (List ℕ × List (List ℕ))} : ∀ {A A' : Set (List ℕ)}, GoodL C0 κ LL R N A L →
    A ⊆ A' → GoodL C0 κ LL R N A' L := by
  induction L with
  | nil => intros; trivial
  | cons c L ih => intro A A' h hA; exact ⟨h.1.mono hA, ih h.2 (Set.union_subset_union_left _ hA)⟩

theorem GoodL.append {L L' : List (List ℕ × List (List ℕ))} : ∀ {A : Set (List ℕ)}, GoodL C0 κ LL R N A L →
    GoodL C0 κ LL R N (A ∪ {w | w ∈ L.map Prod.fst}) L' → GoodL C0 κ LL R N A (L ++ L') := by
  induction L with
  | nil => intro A _ h; exact h.mono (by simp)
  | cons c L ih =>
    intro A h h'
    refine ⟨h.1, ih h.2 (h'.mono ?_)⟩
    intro w hw
    simp only [List.map_cons, List.mem_cons, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at hw ⊢
    tauto

theorem GoodL.flatMap {ι : Type} {f : ι → List (List ℕ × List (List ℕ))} (l : List ι) {A : Set (List ℕ)}
    (h : ∀ x ∈ l, GoodL C0 κ LL R N A (f x)) : GoodL C0 κ LL R N A (l.flatMap f) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.flatMap_cons]
    exact (h x (by simp)).append ((ih fun y hy => h y (List.mem_cons_of_mem _ hy)).mono Set.subset_union_left)

theorem GoodL.all {L : List (List ℕ × List (List ℕ))} : ∀ {A : Set (List ℕ)}, (∀ c ∈ L, Good C0 κ LL R N A c) →
    GoodL C0 κ LL R N A L := by
  induction L with
  | nil => intros; trivial
  | cons c L ih =>
    intro A h
    exact ⟨h c (by simp), ih fun d hd => (h d (List.mem_cons_of_mem _ hd)).mono Set.subset_union_left⟩

open Finset in
theorem run_cost (hC0 : 1 ≤ C0) : ∀ (L : List (List ℕ × List (List ℕ))) (S : St), GoodL C0 κ LL R N (Av S) L →
    sz (run C0 L S) + (LL.filter fun z => z ∉ Av (run C0 L S)).card * (N * R) ≤
      sz S + (LL.filter fun z => z ∉ Av S).card * (N * R) +
        ∑ w ∈ (L.map Prod.fst).toFinset.filter (fun w => w ∉ Av S), κ w := by
  intro L
  induction L with
  | nil =>
    intro S _
    simp only [run, List.foldl_nil, List.map_nil, List.toFinset_nil, filter_empty, sum_empty, add_zero]
    exact le_rfl
  | cons c L ih =>
    intro S h
    have h1 := cmd_cost hC0 h.1
    obtain ⟨a1, a2⟩ := cmd_av C0 S c
    have h2 := ih (cmd C0 S c) (h.2.mono (Set.union_subset a1 (Set.singleton_subset_iff.2 a2)))
    have e : run C0 (c :: L) S = run C0 L (cmd C0 S c) := rfl
    rw [e]
    refine h2.trans ?_
    have h3 : ∑ w ∈ (L.map Prod.fst).toFinset.filter (fun w => w ∉ Av (cmd C0 S c)), κ w +
        (if c.1 ∈ Av S then 0 else κ c.1) ≤ ∑ w ∈ ((c :: L).map Prod.fst).toFinset.filter (fun w => w ∉ Av S), κ w := by
      have sub1 : (L.map Prod.fst).toFinset.filter (fun w => w ∉ Av (cmd C0 S c)) ⊆
          ((c :: L).map Prod.fst).toFinset.filter (fun w => w ∉ Av S) := by
        intro w hw
        obtain ⟨b1, b2⟩ := mem_filter.1 hw
        exact mem_filter.2 ⟨by simp only [List.map_cons, List.toFinset_cons, mem_insert]; exact Or.inr b1, fun h' => b2 (a1 h')⟩
      split_ifs with hc
      · exact sum_le_sum_of_subset sub1
      · have hni : c.1 ∉ (L.map Prod.fst).toFinset.filter (fun w => w ∉ Av (cmd C0 S c)) :=
          fun hw => (mem_filter.1 hw).2 a2
        rw [add_comm, ← sum_insert hni]
        exact sum_le_sum_of_subset (insert_subset (mem_filter.2 ⟨by simp, hc⟩) sub1)
    omega

end

/-! ## The state is a grammar -/

theorem ok_snoc {S : St} (h : Ok S) {w : List ℕ} (hw : w ≠ []) : Ok (S ++ [(w, best S w)]) := by
  have key : ∀ r : List (ℕ ⊕ ℕ), (∀ j, Sum.inr j ∈ r → j < S.length) →
      r.flatMap (symW (S ++ [(w, best S w)])) = r.flatMap (symW S) := by
    intro r hr
    refine List.flatMap_congr fun e he => ?_
    rcases e with a | j
    · rfl
    · simp only [symW, List.map_append]
      exact List.getD_append _ _ _ _ (by simpa using hr j he)
  intro i x hx
  rcases Nat.lt_trichotomy i S.length with hi | hi | hi
  · rw [List.getElem?_append_left hi] at hx
    obtain ⟨h1, h2, h3⟩ := h i x hx
    exact ⟨h1, h2, by rw [key _ fun j hj => (h2 j hj).trans hi]; exact h3⟩
  · subst hi
    have : x = (w, best S w) := by simpa using hx.symm
    subst this
    obtain ⟨h1, h2, h3⟩ := best_spec S hw
    exact ⟨h3, h2, by rw [key _ h2]; exact h1⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx

theorem wr_ok {S : St} (h : Ok S) {w : List ℕ} (hw : w ≠ []) : Ok (wr S w) := by
  unfold wr; split_ifs
  exacts [h, ok_snoc h hw]

theorem wrs_ok {ps : List (List ℕ)} (hp : ∀ p ∈ ps, p ≠ []) : ∀ {S : St}, Ok S → Ok (ps.foldl wr S) := by
  induction ps with
  | nil => intro S h; exact h
  | cons p ps ih =>
    intro S h
    exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (wr_ok h (hp p (by simp)))

theorem run_ok {C0 : ℕ} {L : List (List ℕ × List (List ℕ))} (hL : ∀ c ∈ L, c.1 ≠ [] ∧ ∀ p ∈ c.2, p ≠ []) :
    ∀ {S : St}, Ok S → Ok (run C0 L S) := by
  induction L with
  | nil => intro S h; exact h
  | cons c L ih =>
    intro S h
    refine ih (fun d hd => hL d (List.mem_cons_of_mem _ hd)) ?_
    obtain ⟨h1, h2⟩ := hL c (by simp)
    unfold cmd; split_ifs
    · exact wr_ok h h1
    · exact wr_ok (wrs_ok h2 h) h1

/-- the grammar of a state -/
def gr (S : St) : Gram ℕ := S.map Prod.snd

theorem gr_size (S : St) : size (gr S) = sz S := by simp [size, gr, sz, Function.comp_def]

theorem gr_values {S : St} (h : Ok S) : values (gr S) = S.map Prod.fst := by
  induction S using List.reverseRecOn with
  | nil => rfl
  | append_singleton S x ih =>
    have h' : Ok S := fun i y hy => by
      have hi := (List.getElem?_eq_some_iff.1 hy).1
      obtain ⟨h1, h2, h3⟩ := h i y (by rw [List.getElem?_append_left hi]; exact hy)
      refine ⟨h1, h2, ?_⟩
      rw [← h3]
      refine (List.flatMap_congr fun e he => ?_)
      rcases e with a | j
      · rfl
      · simp only [symW, List.map_append]
        exact (List.getD_append _ _ _ _ (by have := h2 j he; simp; omega)).symm
    have ih := ih h'
    have e : gr (S ++ [x]) = gr S ++ [x.2] := by simp [gr]
    obtain ⟨-, h2, h3⟩ := h S.length x (by simp)
    rw [e, values_snoc, ih, List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine Eq.trans (List.flatMap_congr fun e he => ?_) h3
    rcases e with a | j
    · rfl
    · simp only [symW, symbol, List.map_append]
      exact (List.getD_append _ _ _ _ (by have := h2 j he; simpa using this)).symm

/-- the final rule -/
theorem fin_generates {S : St} (h : Ok S) {T : List ℕ} (hT : T ≠ []) :
    Generates (gr (S ++ [(T, best S T)])) T := by
  have h1 := ok_snoc h hT
  refine ⟨fun i r hr => ?_, by rw [gr_values h1]; simp⟩
  unfold gr at hr
  rw [List.getElem?_map] at hr
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨a1, a2, -⟩ := h1 i x hx
  exact ⟨a1, a2⟩

end Grammar
