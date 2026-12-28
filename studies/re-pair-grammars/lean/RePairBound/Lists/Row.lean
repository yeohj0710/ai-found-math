import RePairBound.Lists.Inside
import RePairBound.Substring

/-! Byte-pair encoding on a list of words is a run of Re-Pair on the words in a row, each followed by a letter that occurs once. -/

open Finset
set_option linter.all false
namespace RP
variable {α : Type*}
namespace Grammar
variable (g : Grammar α)
/-- a grammar in the model of cuts, with its depth -/
theorem hier4 {s : List α} (hs : g.exp g.start = s) (s0 : s ≠ []) {h : ℕ} (hh : ∀ v, g.rk v < h) : ∃ (B : Hier (letterAt s) (s.length) g.size) (φ : g.V ≃ B.V), Deep B h ∧ φ g.start = B.root ∧ (∀ v, B.len (φ v) = (g.exp v).length) ∧ (∀ v o, o ∈ B.Occ (φ v) ↔ g.At v o) ∧
    (∀ v, B.joins (φ v) = (range (g.rhs v).length).image (g.off v)) ∧ (∀ v r, r ∈ B.refs (φ v) ↔ ∃ i u, (g.rhs v)[i]? = some (Sum.inr u) ∧ r = (g.off v i, φ u)) ∧ ∀ v, (B.refs (φ v)).card ≤ (g.rhs v).length := by
  classical
  have g1 : 1 ≤ g.size := by
    have : 1 ≤ (g.rhs g.start).length := by
      rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff]
      intro h; rw [exp_eq, h] at hs; exact s0 (by rw [← hs]; rfl)
    exact this.trans (single_le_sum (f := fun v => (g.rhs v).length) (fun _ _ => Nat.zero_le _) (mem_univ g.start))
  obtain ⟨J, hJ⟩ : ∃ J : g.V → Finset ℤ, J = fun v => (range (g.rhs v).length).image (g.off v) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : g.V → Finset (ℤ × g.V), F = fun v => (range (g.rhs v).length).biUnion fun i => match (g.rhs v)[i]? with
    | some (Sum.inr u) => {(g.off v i, u)}
    | _ => ∅ := ⟨_, rfl⟩
  have mF : ∀ v r, r ∈ F v ↔ ∃ i, (g.rhs v)[i]? = some (Sum.inr r.2) ∧ r.1 = g.off v i := by
    intro v r; rw [hF]; simp only [mem_biUnion, mem_range]
    constructor
    · rintro ⟨i, _, h⟩
      split at h
      · rename_i u hu; rw [mem_singleton] at h; subst h; exact ⟨i, hu, rfl⟩
      · exact absurd h (notMem_empty _)
    · rintro ⟨i, h1, h2⟩
      refine ⟨i, (List.getElem?_eq_some_iff.1 h1).1, ?_⟩
      rw [h1]; simp only [mem_singleton]; exact Prod.ext h2 rfl
  refine ⟨⟨g.V, g.fin, fun v => (g.exp v).length, fun v => {o | g.At v o}, g.start, J, F, g.rk, At.root, by rw [hs], ?_, ?_, ?_, ?_, ?_, ?_, g1⟩, Equiv.refl _, ?_, rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun v => by show J v = _; rw [hJ], fun v r => ?_, fun v => ?_⟩
  · intro v o ho; have := g.at_word hs ho; exact ⟨this.1, this.2.1⟩
  · intro v o ho o' ho' i i1 i2
    have a := (g.at_word hs ho).2.2 i.toNat (by omega); have b := (g.at_word hs ho').2.2 i.toNat (by omega)
    rw [Int.toNat_of_nonneg i1] at a b; rw [a, b]
  · intro v r hr
    obtain ⟨i, h1, h2⟩ := (mF v r).1 hr
    obtain ⟨hi, hu⟩ := List.getElem?_eq_some_iff.1 h1
    refine ⟨by rw [h2]; exact g.off_nonneg v i, ?_, g.acyclic v r.2 (hu ▸ List.getElem_mem hi), fun o ho => by rw [h2]; exact At.child ho h1⟩
    have e := g.off_succ v hi; rw [hu] at e
    have e2 : (g.sym (Sum.inr r.2)) = g.exp r.2 := rfl
    rw [e2] at e
    have mono : g.off v (i+1) ≤ g.off v (g.rhs v).length := by
      unfold off
      have : ((g.rhs v).take (i+1)).flatMap g.sym <+: ((g.rhs v).take (g.rhs v).length).flatMap g.sym := by
        rw [List.take_length]
        nth_rw 2 [← List.take_append_drop (i+1) (g.rhs v)]
        rw [List.flatMap_append]; exact List.prefix_append _ _
      exact_mod_cast this.length_le
    rw [off_end] at mono; rw [h2]; omega
  · intro v d1 d2 h1 h2 h3
    -- the last symbol that begins no later than `d1`
    have ex : ∃ i, d1 < g.off v (i+1) := ⟨(g.rhs v).length, by
      have : g.off v ((g.rhs v).length+1) = g.off v (g.rhs v).length := by unfold off; rw [List.take_of_length_le (by omega), List.take_length]
      rw [this, off_end]; omega⟩
    obtain ⟨i, hi⟩ : ∃ i, i = Nat.find ex := ⟨_, rfl⟩
    have i1 : d1 < g.off v (i+1) := hi ▸ Nat.find_spec ex
    have i2 : g.off v i ≤ d1 := by
      rcases i with _ | i
      · rw [off_zero]; exact h1
      · by_contra hh; push Not at hh; have := Nat.find_min' ex hh; omega
    have i3 : i < (g.rhs v).length := by
      by_contra hh; push Not at hh
      have : g.off v i = g.off v (g.rhs v).length := by unfold off; rw [List.take_of_length_le hh, List.take_length]
      rw [this, off_end] at i2; omega
    by_cases c : g.off v (i+1) < d2
    · left
      refine ⟨_, ?_, i1, c⟩
      rw [hJ]; refine mem_image_of_mem _ (mem_range.2 ?_)
      by_contra hh
      rw [show i+1 = (g.rhs v).length by omega, off_end] at c; omega
    · right
      push Not at c
      have e := g.off_succ v i3
      rcases hc : (g.rhs v)[i] with a | u
      · rw [hc] at e
        have e2 : (g.sym (Sum.inl a)).length = 1 := rfl
        rw [e2] at e; push_cast at e; omega
      · rw [hc] at e
        have e2 : (g.sym (Sum.inr u)) = g.exp u := rfl
        rw [e2] at e
        exact ⟨(g.off v i, u), (mF v _).2 ⟨i, by rw [List.getElem?_eq_getElem i3, hc], rfl⟩, i2, by show d2 ≤ g.off v i + ((g.exp u).length : ℤ); omega⟩
  · unfold size; refine sum_le_sum fun v _ => ?_
    rw [hJ]; exact card_image_le.trans (card_range _).le
  · unfold size; refine sum_le_sum fun v _ => ?_
    rw [hF]; refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by rw [card_range, smul_eq_mul, mul_one])
    split <;> simp
  · refine ⟨fun v => by positivity, ?_, ?_⟩
    · intro v v' r r' o o' hr hr' ho ho' e l0 ep
      obtain ⟨i, h1, h2⟩ := (mF v r).1 hr
      obtain ⟨i', h1', h2'⟩ := (mF v' r').1 hr'
      have l0 : 0 < ((g.exp r.2).length : ℤ) := l0
      have s1 : g.St (o+r.1) (v, o) (r.2, o+r.1) := ⟨⟨i, h1, by rw [h2]⟩, le_rfl, by show o+r.1 < o+r.1+((g.exp r.2).length:ℤ); omega⟩
      have s2 : g.St (o+r.1) (v', o') (r.2, o+r.1) := ⟨⟨i', by rw [e]; exact h1', by rw [ep, h2']⟩, le_rfl, by show o+r.1 < o+r.1+((g.exp r.2).length:ℤ); omega⟩
      have := g.par1 (g.reach ho (g.st_up s1).1 (g.st_up s1).2) (g.reach ho' (g.st_up s2).1 (g.st_up s2).2) s1 s2
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨rfl, Prod.ext (by omega) e, rfl⟩
    · intro z Q hQ
      have : Q.card ≤ (range h).card := card_le_card_of_injOn (fun k => g.rk k.1) (fun k _ => mem_coe.2 (mem_range.2 (hh k.1))) (by
        rintro ⟨v, o⟩ hk ⟨v', o'⟩ hk' e
        obtain ⟨a1, a2, a3⟩ := hQ _ hk; obtain ⟨b1, b2, b3⟩ := hQ _ hk'
        have := g.node_eq (g.reach a1 a2.le a3) (g.reach b1 b2.le b3) e
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this; rfl)
      rwa [card_range] at this
  · refine (mF v r).trans ⟨fun ⟨i, h1, h2⟩ => ⟨i, r.2, h1, Prod.ext h2 rfl⟩, ?_⟩
    rintro ⟨i, u, h1, rfl⟩; exact ⟨i, h1, rfl⟩
  · show (F v).card ≤ _
    rw [hF]; refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by rw [card_range, smul_eq_mul, mul_one])
    split <;> simp
end Grammar
namespace Li
/-! ### Words separated by letters that occur once -/
/-- the words in a row, the `k`-th one followed by its own separator `inr k` -/
def row : ℕ → List (List α) → List (α ⊕ ℕ)
  | _, [] => []
  | k, W :: S => W.map Sum.inl ++ Sum.inr k :: row (k+1) S
/-- tokens of the words as tokens of the row -/
def emb : α ⊕ ℕ → (α ⊕ ℕ) ⊕ ℕ := Sum.elim (fun a => Sum.inl (Sum.inl a)) Sum.inr
def sep (k : ℕ) : (α ⊕ ℕ) ⊕ ℕ := Sum.inl (Sum.inr k)
def big : ℕ → List (List (α ⊕ ℕ)) → List ((α ⊕ ℕ) ⊕ ℕ)
  | _, [] => []
  | k, W :: S => W.map emb ++ sep k :: big (k+1) S
lemma emb_inj : Function.Injective (emb (α := α)) := by
  rintro (a | a) (b | b) h <;> simp [emb] at h ⊢ <;> exact h
lemma emb_sep (x : α ⊕ ℕ) (k : ℕ) : emb x ≠ sep k := by rcases x with x | x <;> simp [emb, sep]
lemma emb_or (x : (α ⊕ ℕ) ⊕ ℕ) : (∃ y, x = emb y) ∨ ∃ k, x = sep k := by
  rcases x with (x | x) | x
  · exact Or.inl ⟨Sum.inl x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩
  · exact Or.inl ⟨Sum.inr x, rfl⟩
lemma big_start : ∀ (S : List (List α)) (k : ℕ), big k (S.map fun W => W.map Sum.inl) = (row k S).map Sum.inl
  | [], _ => rfl
  | W :: S, k => by
    rw [List.map_cons, big, row, big_start S (k+1), List.map_append, List.map_cons, List.map_map, List.map_map]; rfl
section
variable {σ : Type*} [DecidableEq σ]
/-- a letter outside the pair splits the scan -/
lemma rep_split {x y z s : σ} (h1 : s ≠ x) (h2 : s ≠ y) (B : List σ) : ∀ A : List σ, rep x y z (A ++ s :: B) = rep x y z A ++ s :: rep x y z B ∧ cnt x y (A ++ s :: B) = cnt x y A + cnt x y B
  | [] => by
    cases B with
    | nil => simp [rep, cnt]
    | cons b B => simp [rep, cnt, h1]
  | [a] => by
    have := rep_split (z := z) h1 h2 B []
    simp only [List.nil_append] at this
    have c : ¬ (a = x ∧ s = y) := fun h => h2 h.2
    simp only [List.cons_append, List.nil_append]
    rw [show rep x y z (a :: s :: B) = a :: rep x y z (s :: B) by rw [rep, if_neg c], show cnt x y (a :: s :: B) = cnt x y (s :: B) by rw [cnt, if_neg c], this.1, this.2]; simp [rep, cnt]
  | a :: b :: A => by
    have i1 := rep_split (z := z) h1 h2 B A; have i2 := rep_split (z := z) h1 h2 B (b :: A)
    simp only [List.cons_append] at i2 ⊢
    rw [rep, cnt, rep, cnt]
    split_ifs with c
    · rw [i1.1, i1.2]; exact ⟨rfl, by omega⟩
    · rw [i2.1, i2.2]; exact ⟨rfl, rfl⟩
lemma cnt_count {σ : Type*} [DecidableEq σ] [BEq σ] [LawfulBEq σ] (x y : σ) (T : List σ) : cnt x y T ≤ T.count x ∧ cnt x y T ≤ T.count y := by
  fun_induction cnt x y T with
  | case1 => simp
  | case2 a => simp
  | case3 a b t c ih =>
    obtain ⟨rfl, rfl⟩ := c
    rw [List.count_cons, List.count_cons, List.count_cons, List.count_cons]
    simp only [beq_self_eq_true, if_true]; split_ifs <;> omega
  | case4 a b t c ih =>
    have e1 := List.count_le_count_cons (a := x) (b := a) (l := b :: t); have e2 := List.count_le_count_cons (a := y) (b := a) (l := b :: t); omega
end
variable [DecidableEq α]
/-- the score of a pair: its disjoint matches in all words together -/
def score (x y : α ⊕ ℕ) (T : List (List (α ⊕ ℕ))) : ℕ := (T.map (cnt x y)).sum
lemma big_rep (x y z : α ⊕ ℕ) : ∀ (T : List (List (α ⊕ ℕ))) (k : ℕ), rep (emb x) (emb y) (emb z) (big k T) = big k (T.map (rep x y z)) ∧ cnt (emb x) (emb y) (big k T) = score x y T
  | [], _ => ⟨rfl, rfl⟩
  | W :: T, k => by
    obtain ⟨i1, i2⟩ := big_rep x y z T (k+1)
    obtain ⟨j1, j2⟩ := rep_split (z := emb z) (emb_sep x k).symm (emb_sep y k).symm (big (k+1) T) (W.map emb)
    obtain ⟨m1, m2⟩ := rep_ren (S := Set.univ) (f := emb) (f' := emb) emb_inj.injOn (fun _ _ => rfl) (z := z) (Set.mem_univ x) (Set.mem_univ y) W fun _ _ => Set.mem_univ _
    rw [big, j1, j2, i1, i2, m1, m2]; exact ⟨rfl, by simp [score]⟩
lemma big_count (m : ℕ) : ∀ (T : List (List (α ⊕ ℕ))) (k : ℕ), (big k T).count (sep m) ≤ (if k ≤ m then 1 else 0)
  | [], _ => by simp [big]
  | W :: T, k => by
    have i := big_count m T (k+1)
    have e : (W.map emb).count (sep m) = 0 := List.count_eq_zero.2 fun h => by obtain ⟨a, _, h⟩ := List.mem_map.1 h; exact emb_sep a m h
    rw [big, List.count_append, e, List.count_cons]
    by_cases c : k = m
    · subst c; simp at i ⊢; omega
    · have : ¬ ((sep k : (α ⊕ ℕ) ⊕ ℕ) == sep m) = true := by simp [sep, c]
      rw [if_neg this]; split_ifs at i ⊢ <;> omega
/-- **Byte-pair encoding on a list of words** (a word that occurs `a` times is listed `a` times). `BPE S t T`: after `t` merges the words `S` have become the rows of tokens `T`.
In every step a pair with the largest score is replaced in all words, in each word in one scan from the left. Ties are free, and no match crosses the border of a word. -/
inductive BPE (S : List (List α)) : ℕ → List (List (α ⊕ ℕ)) → Prop
  | start : BPE S 0 (S.map fun W => W.map Sum.inl)
  | step {t : ℕ} {T : List (List (α ⊕ ℕ))} (x y : α ⊕ ℕ) : BPE S t T → 1 ≤ score x y T → (∀ u v, score u v T ≤ score x y T) → BPE S (t+1) (T.map (rep x y (Sum.inr t)))
/-- it is a run of Re-Pair on the row -/
lemma BPE.repair {S : List (List α)} {t : ℕ} {T : List (List (α ⊕ ℕ))} (h : BPE S t T) : RePair (row 0 S) t (big 0 T) ∧ T.length = S.length := by
  induction h with
  | start => rw [big_start]; exact ⟨RePair.start, by simp⟩
  | @step t T x y _ h1 mx ih =>
    obtain ⟨ih, il⟩ := ih
    refine ⟨?_, by simpa using il⟩
    obtain ⟨e1, e2⟩ := big_rep x y (Sum.inr t) T 0
    rw [← e1]
    refine RePair.step (emb x) (emb y) ih (by rw [e2]; exact h1) fun u v => ?_
    rw [e2]
    have one : ∀ m, (big 0 T).count (sep m) ≤ 1 := fun m => (big_count m T 0).trans (by simp)
    rcases emb_or u with ⟨u, rfl⟩ | ⟨m, rfl⟩
    · rcases emb_or v with ⟨v, rfl⟩ | ⟨m, rfl⟩
      · rw [(big_rep u v v T 0).2]; exact mx u v
      · exact ((cnt_count _ _ _).2.trans (one m)).trans h1
    · exact ((cnt_count _ _ _).1.trans (one m)).trans h1
/-- the number of tokens beyond one per word -/
def excess {β : Type*} (T : List (List β)) : ℕ := (T.map fun W => W.length - 1).sum
end Li
end RP
