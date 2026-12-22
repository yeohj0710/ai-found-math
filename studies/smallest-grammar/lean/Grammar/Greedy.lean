import Grammar.PolyLib

/-! # Choosing two colours one label at a time (derandomized)

A clause is a weight and a list of labels with wanted colours. If the colours were random, a clause
with `m` labels would come true with probability `2^-m`. The greedy choice is at least as good. -/

namespace Grammar

variable {Λ : Type} [DecidableEq Λ]

/-- the value of a clause when the labels in `A` have their colours; `O` lists the labels coloured
`true`; `pw r` stands for `2^(M-r)` -/
def cval (pw : List ℕ) (A O : List Λ) (c : ℕ × List (Λ × Bool)) : ℕ :=
  if c.2.all (fun y => !decide (y.1 ∈ A) || decide (decide (y.1 ∈ O) = y.2)) then
    c.1 * pw.getD (c.2.filter fun y => !decide (y.1 ∈ A)).length 0 else 0

def pot (pw : List ℕ) (cs : List (ℕ × List (Λ × Bool))) (A O : List Λ) : ℕ :=
  (cs.map (cval pw A O)).sum

def gstep (pw : List ℕ) (cs : List (ℕ × List (Λ × Bool))) (s : List Λ × List Λ) (x : Λ) : List Λ × List Λ :=
  (x :: s.1, if pot pw cs (x :: s.1) (x :: s.2) ≤ pot pw cs (x :: s.1) s.2 then x :: s.2 else s.2)

/-- the labels coloured `true` -/
def greedy (pw : List ℕ) (cs : List (ℕ × List (Λ × Bool))) (L : List Λ) : List Λ :=
  (L.foldl (gstep pw cs) ([], [])).2

theorem clause_split {pw : List ℕ} {M : ℕ} (hpw : ∀ r, r ≤ M → pw.getD r 0 = 2 ^ (M - r)) {A O : List Λ} {x : Λ}
    (hx : x ∉ A) (hO : ∀ y ∈ O, y ∈ A) (c : ℕ × List (Λ × Bool)) (hc : (c.2.map Prod.fst).Nodup)
    (hM : c.2.length ≤ M) :
    cval pw (x :: A) (x :: O) c + cval pw (x :: A) O c ≤ 2 * cval pw A O c := by
  have hxO : x ∉ O := fun h => hx (hO x h)
  obtain ⟨w, l⟩ := c
  simp only at hc hM
  by_cases hl : ∃ b, (x, b) ∈ l
  · obtain ⟨b, hb⟩ := hl
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hb
    simp only [List.map_append, List.map_cons] at hc
    have n1 : ∀ y ∈ l1, y.1 ≠ x := fun y hy h => by
      have := (List.nodup_append.1 hc).2.2 y.1 (List.mem_map_of_mem hy) x (by simp)
      exact this h
    have n2 : ∀ y ∈ l2, y.1 ≠ x := fun y hy h => by
      have := (List.nodup_cons.1 (List.nodup_append.1 hc).2.1).1
      exact this (h ▸ List.mem_map_of_mem hy)
    have aux : ∀ l' : List (Λ × Bool), (∀ y ∈ l', y.1 ≠ x) → ∀ O' : List Λ, (O' = O ∨ O' = x :: O) →
        (l'.all fun y => !decide (y.1 ∈ x :: A) || decide (decide (y.1 ∈ O') = y.2)) =
          (l'.all fun y => !decide (y.1 ∈ A) || decide (decide (y.1 ∈ O) = y.2)) ∧
        (l'.filter fun y => !decide (y.1 ∈ x :: A)) = l'.filter fun y => !decide (y.1 ∈ A) := by
      intro l' hn O' hO'
      constructor
      · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall₂_congr fun y hy => ?_
        have := hn y hy
        rcases hO' with rfl | rfl <;> simp [this]
      · exact List.filter_congr fun y hy => by have := hn y hy; simp [this]
    simp only [cval, List.all_append, List.all_cons, List.filter_append, List.filter_cons]
    rw [(aux l1 n1 _ (Or.inr rfl)).1, (aux l2 n2 _ (Or.inr rfl)).1, (aux l1 n1 _ (Or.inl rfl)).1,
      (aux l2 n2 _ (Or.inl rfl)).1, (aux l1 n1 _ (Or.inl rfl)).2, (aux l2 n2 _ (Or.inl rfl)).2]
    have e1 : decide (x ∈ x :: A) = true := by simp
    have e2 : decide (x ∈ A) = false := by simpa using hx
    have e3 : decide (x ∈ x :: O) = true := by simp
    have e4 : decide (x ∈ O) = false := by simpa using hxO
    simp only [e1, e2, e3, e4]
    set a := (l1.all fun y => !decide (y.1 ∈ A) || decide (decide (y.1 ∈ O) = y.2))
    set d := (l2.all fun y => !decide (y.1 ∈ A) || decide (decide (y.1 ∈ O) = y.2))
    set F1 := l1.filter fun y => !decide (y.1 ∈ A) with hF1
    set F2 := l2.filter fun y => !decide (y.1 ∈ A) with hF2
    have b1 : F1.length ≤ l1.length := List.length_filter_le _ _
    have b2 : F2.length ≤ l2.length := List.length_filter_le _ _
    simp only [List.length_append, List.length_cons] at hM
    have p1 := hpw (F1.length + F2.length) (by omega)
    have p2 := hpw (F1.length + (F2.length + 1)) (by omega)
    have p3 : 2 ^ (M - (F1.length + F2.length)) = 2 * 2 ^ (M - (F1.length + (F2.length + 1))) := by
      rw [← pow_succ']; congr 1; omega
    have p4 : w * pw.getD (F1.length + F2.length) 0 ≤ 2 * (w * pw.getD (F1.length + (F2.length + 1)) 0) := by
      rw [p1, p2, p3]; exact le_of_eq (by ring)
    cases a <;> cases d <;> cases b <;> simp <;> simpa using p4
  · have aux : ∀ O' : List Λ, (O' = O ∨ O' = x :: O) → cval pw (x :: A) O' (w, l) = cval pw A O (w, l) := by
      intro O' hO'
      have hn : ∀ y ∈ l, y.1 ≠ x := fun y hy h => hl ⟨y.2, by rw [← h]; exact hy⟩
      unfold cval
      have e1 : (l.all fun y => !decide (y.1 ∈ x :: A) || decide (decide (y.1 ∈ O') = y.2)) =
          (l.all fun y => !decide (y.1 ∈ A) || decide (decide (y.1 ∈ O) = y.2)) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall₂_congr fun y hy => ?_
        have := hn y hy
        rcases hO' with rfl | rfl <;> simp [this]
      have e2 : (l.filter fun y => !decide (y.1 ∈ x :: A)) = l.filter fun y => !decide (y.1 ∈ A) :=
        List.filter_congr fun y hy => by have := hn y hy; simp [this]
      simp only [e1, e2]
    rw [aux _ (Or.inl rfl), aux _ (Or.inr rfl)]; omega

theorem gstep_le {pw : List ℕ} {M : ℕ} (hpw : ∀ r, r ≤ M → pw.getD r 0 = 2 ^ (M - r))
    {cs : List (ℕ × List (Λ × Bool))} (hcs : ∀ c ∈ cs, (c.2.map Prod.fst).Nodup ∧ c.2.length ≤ M)
    {A O : List Λ} {x : Λ} (hx : x ∉ A) (hO : ∀ y ∈ O, y ∈ A) :
    pot pw cs (gstep pw cs (A, O) x).1 (gstep pw cs (A, O) x).2 ≤ pot pw cs A O := by
  have h : pot pw cs (x :: A) (x :: O) + pot pw cs (x :: A) O ≤ 2 * pot pw cs A O := by
    unfold pot
    rw [← List.sum_map_add, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun c hc => clause_split hpw hx hO c (hcs c hc).1 (hcs c hc).2
  simp only [gstep]
  split_ifs with h' <;> omega

/-- the clauses that come true have at most the expected total weight -/
theorem greedy_le {pw : List ℕ} {M : ℕ} (hpw : ∀ r, r ≤ M → pw.getD r 0 = 2 ^ (M - r))
    {cs : List (ℕ × List (Λ × Bool))} (hcs : ∀ c ∈ cs, (c.2.map Prod.fst).Nodup ∧ c.2.length ≤ M)
    {L : List Λ} (hL : L.Nodup) (hcL : ∀ c ∈ cs, ∀ y ∈ c.2, y.1 ∈ L) :
    (cs.map fun c => if ∀ y ∈ c.2, (y.1 ∈ greedy pw cs L ↔ y.2 = true) then c.1 * 2 ^ M else 0).sum ≤
      (cs.map fun c => c.1 * 2 ^ (M - c.2.length)).sum := by
  have key : ∀ (l : List Λ) (s : List Λ × List Λ), l.Nodup → (∀ x ∈ l, x ∉ s.1) → (∀ y ∈ s.2, y ∈ s.1) →
      pot pw cs (l.foldl (gstep pw cs) s).1 (l.foldl (gstep pw cs) s).2 ≤ pot pw cs s.1 s.2 ∧
      (∀ x, x ∈ (l.foldl (gstep pw cs) s).1 ↔ x ∈ l ∨ x ∈ s.1) := by
    intro l
    induction l with
    | nil => intro s _ _ _; exact ⟨le_rfl, fun x => by simp⟩
    | cons x l ih =>
      intro s h1 h2 h3
      have h4 := List.nodup_cons.1 h1
      obtain ⟨g1, g2⟩ := ih (gstep pw cs s x) h4.2 (fun y hy => by
          have : y ≠ x := fun h => h4.1 (h ▸ hy)
          have := h2 y (List.mem_cons_of_mem _ hy)
          simp [gstep, *]) (fun y hy => by
          simp only [gstep] at hy ⊢
          split_ifs at hy
          · rcases List.mem_cons.1 hy with rfl | hy
            · simp
            · exact List.mem_cons_of_mem _ (h3 y hy)
          · exact List.mem_cons_of_mem _ (h3 y hy))
      refine ⟨g1.trans (gstep_le (A := s.1) (O := s.2) hpw hcs (h2 x (by simp)) h3), fun y => ?_⟩
      rw [List.foldl_cons, g2 y]; simp only [gstep, List.mem_cons]; tauto
  obtain ⟨k1, k2⟩ := key L ([], []) hL (by simp) (by simp)
  have e1 : pot pw cs ([] : List Λ) [] = (cs.map fun c => c.1 * 2 ^ (M - c.2.length)).sum := by
    unfold pot
    congr 1
    refine List.map_congr_left fun c hc => ?_
    have := hpw _ (hcs c hc).2
    simp only [List.getD_eq_getElem?_getD] at this
    simp [cval, this]
  rw [← e1]
  refine le_trans (le_of_eq ?_) k1
  unfold pot
  congr 1
  refine List.map_congr_left fun c hc => ?_
  have hA : ∀ y ∈ c.2, y.1 ∈ (L.foldl (gstep pw cs) ([], [])).1 := fun y hy => (k2 _).2 (Or.inl (hcL c hc y hy))
  unfold cval greedy
  have e2 : (c.2.filter fun y => !decide (y.1 ∈ (L.foldl (gstep pw cs) ([], [])).1)) = [] :=
    List.filter_eq_nil_iff.2 fun y hy => by simp [hA y hy]
  rw [e2, List.length_nil, hpw 0 (Nat.zero_le _), Nat.sub_zero]
  refine if_congr ?_ rfl rfl
  rw [List.all_eq_true]
  refine forall₂_congr fun y hy => ?_
  have := hA y hy
  cases y.2 <;> simp [this]

end Grammar
