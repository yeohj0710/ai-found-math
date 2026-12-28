import RePairBound.Lists.Row

/-! The grammar of the row, and Theorem 5 of paper 4 for a list in which words may repeat. -/

open Finset
set_option linter.all false
namespace RP.Li
variable {α : Type}
/-- the rule that lists the words -/
def rr {V : Type} : ℕ → List V → List ((α ⊕ ℕ) ⊕ Option (V ⊕ V))
  | _, [] => []
  | k, v :: vs => Sum.inr (some (Sum.inr v)) :: Sum.inl (Sum.inr k) :: rr (k+1) vs
lemma rr_len {V : Type} : ∀ (vs : List V) (k : ℕ), (rr (α := α) k vs).length = 2 * vs.length
  | [], _ => rfl
  | v :: vs, k => by rw [rr, List.length_cons, List.length_cons, rr_len vs, List.length_cons]; ring
lemma rr_inl {V : Type} : ∀ (vs : List V) (k i : ℕ) (a : α ⊕ ℕ), (rr k vs)[i]? = some (Sum.inl a) → ∃ m, a = Sum.inr m
  | [], _, i, a, h => by simp [rr] at h
  | v :: vs, k, 0, a, h => by simp [rr] at h
  | v :: vs, k, 1, a, h => by simp [rr] at h; exact ⟨k, h.symm⟩
  | v :: vs, k, i+2, a, h => rr_inl vs (k+1) i a (by simpa [rr] using h)
lemma rr_inr {V : Type} : ∀ (vs : List V) (k i : ℕ) (u : Option (V ⊕ V)), (rr (α := α) k vs)[i]? = some (Sum.inr u) → (∃ v, u = some (Sum.inr v)) ∧ (∃ m, (rr (α := α) k vs)[i+1]? = some (Sum.inl (Sum.inr m))) ∧ ∀ j, i = j+1 → ∃ m, (rr (α := α) k vs)[j]? = some (Sum.inl (Sum.inr m))
  | [], _, i, a, h => by simp [rr] at h
  | v :: vs, k, 0, u, h => by simp [rr] at h; exact ⟨⟨v, h.symm⟩, ⟨k, by simp [rr]⟩, fun j hj => by omega⟩
  | v :: vs, k, 1, u, h => by simp [rr] at h
  | v :: vs, k, i+2, u, h => by
    obtain ⟨h1, ⟨m, h2⟩, h3⟩ := rr_inr vs (k+1) i u (by simpa [rr] using h)
    refine ⟨h1, ⟨m, by simpa [rr] using h2⟩, fun j hj => ?_⟩
    obtain rfl : j = i+1 := by omega
    rcases i with _ | i
    · exact ⟨k, by simp [rr]⟩
    · obtain ⟨m, hm⟩ := h3 i rfl; exact ⟨m, by simpa [rr] using hm⟩
lemma rr_top {V : Type} : ∀ (vs : List V) (k i : ℕ) (v : V), (rr (α := α) k vs)[i]? = some (Sum.inr (some (Sum.inr v))) → v ∈ vs
  | [], _, i, a, h => by simp [rr] at h
  | v :: vs, k, 0, u, h => by simp [rr] at h; simp [h]
  | v :: vs, k, 1, u, h => by simp [rr] at h
  | v :: vs, k, i+2, u, h => List.mem_cons_of_mem _ (rr_top vs (k+1) i u (by simpa [rr] using h))
/-- the grammar of the row: a start rule, one new variable for each word variable, and the old rules -/
@[reducible] def Gam (g : Grammar α) (h : ℕ) (hh : ∀ v, g.rk v < h) (vs : List g.V) [DecidableEq α] [DecidableEq g.V] : Grammar (α ⊕ ℕ) where
  V := Option (g.V ⊕ g.V)
  fin := inferInstance
  rhs := fun v => match v with
    | none => rr 0 vs
    | some (Sum.inl v) => (g.rhs v).map (Sum.map Sum.inl fun u => some (Sum.inl u))
    | some (Sum.inr v) => if (g.rhs v).length = 0 then [] else [Sum.inr (some (Sum.inl v))]
  rk := fun v => match v with
    | none => h+1
    | some (Sum.inl v) => g.rk v
    | some (Sum.inr _) => h
  start := none
  acyclic := by
    rintro (_ | v | v) u hu
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
      obtain ⟨⟨v, rfl⟩, _⟩ := rr_inr vs 0 i u hi; exact Nat.lt_succ_self h
    · obtain ⟨c, hc, e⟩ := List.mem_map.1 hu
      rcases c with a | c
      · simp at e
      · simp only [Sum.map_inr, Sum.inr.injEq] at e; subst e; exact g.acyclic v c hc
    · simp only at hu; split_ifs at hu with c
      · simp at hu
      · simp only [List.mem_singleton, Sum.inr.injEq] at hu; subst hu; exact hh v
section
variable [DecidableEq α] (g : Grammar α) [DecidableEq g.V] {h : ℕ} (hh : ∀ v, g.rk v < h) (vs : List g.V)
lemma exp_inl : ∀ (n : ℕ) (v : g.V), g.rk v = n → (Gam g h hh vs).exp (some (Sum.inl v)) = (g.exp v).map Sum.inl := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    rw [Grammar.exp_eq (Gam g h hh vs), Grammar.exp_eq g v]
    show ((g.rhs v).map (Sum.map Sum.inl fun u => some (Sum.inl u))).flatMap _ = _
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun c hc => ?_
    rcases c with a | u
    · rfl
    · exact ih _ (by have := g.acyclic v u hc; omega) u rfl
lemma exp_top (v : g.V) : (Gam g h hh vs).exp (some (Sum.inr v)) = (g.exp v).map Sum.inl := by
  rw [Grammar.exp_eq (Gam g h hh vs)]
  show (if (g.rhs v).length = 0 then [] else [Sum.inr (some (Sum.inl v))]).flatMap _ = _
  split_ifs with c
  · rw [Grammar.exp_eq g v, List.length_eq_zero_iff.1 c]; rfl
  · rw [List.flatMap_singleton]; exact exp_inl g hh vs _ v rfl
lemma exp_rr : ∀ (us : List g.V) (k : ℕ), (rr k us).flatMap (Gam g h hh vs).sym = row k (us.map g.exp)
  | [], _ => rfl
  | u :: us, k => by
    rw [rr, List.flatMap_cons, List.flatMap_cons, exp_rr us (k+1), List.map_cons, row, ← exp_top g hh vs u]; rfl
lemma exp_none : (Gam g h hh vs).exp none = row 0 (vs.map g.exp) := by rw [Grammar.exp_eq (Gam g h hh vs)]; exact exp_rr g hh vs vs 0
/-- where the start variable and the word variables occur -/
lemma at_top {u : (Gam g h hh vs).V} {o : ℤ} (H : (Gam g h hh vs).At u o) : (u = (none : Option (g.V ⊕ g.V)) → o = 0) ∧ ∀ v, u = (some (Sum.inr v) : Option (g.V ⊕ g.V)) → ∃ i, (rr (α := α) 0 vs)[i]? = some (Sum.inr (some (Sum.inr v))) ∧ o = (Gam g h hh vs).off none i := by
  induction H with
  | root => exact ⟨fun _ => rfl, fun v hv => by exact absurd hv (by simp [Gam])⟩
  | @child v' u o i _ hu ih =>
    rcases v' with _ | v' | v'
    · obtain rfl := ih.1 rfl
      obtain ⟨⟨v, rfl⟩, _⟩ := rr_inr vs 0 i u hu
      exact ⟨fun h => by simp at h, fun w hw => ⟨i, by rw [← hw]; exact hu, by rw [zero_add]⟩⟩
    · have hu : ((g.rhs v').map (Sum.map Sum.inl fun u => some (Sum.inl u)))[i]? = some (Sum.inr u) := hu
      rw [List.getElem?_map, Option.map_eq_some_iff] at hu
      obtain ⟨c, _, e⟩ := hu
      rcases c with a | c
      · simp at e
      · simp only [Sum.map_inr, Sum.inr.injEq] at e; subst e; exact ⟨fun h => by simp at h, fun w hw => by simp at hw⟩
    · have hu : (if (g.rhs v').length = 0 then [] else [Sum.inr (some (Sum.inl v'))] : List ((α ⊕ ℕ) ⊕ Option (g.V ⊕ g.V)))[i]? = some (Sum.inr u) := hu
      have hu := List.mem_of_getElem? hu
      split_ifs at hu with c
      · simp at hu
      · simp only [List.mem_singleton, Sum.inr.injEq] at hu; subst hu; exact ⟨fun h => by simp at h, fun w hw => by simp at hw⟩
end
/-! ### Separators occur once -/
lemma row_count [DecidableEq α] (m : ℕ) : ∀ (S : List (List α)) (k : ℕ), (row k S).count (Sum.inr m) ≤ (if k ≤ m then 1 else 0)
  | [], _ => by simp [row]
  | W :: S, k => by
    have i := row_count m S (k+1)
    have e : (W.map (Sum.inl : α → α ⊕ ℕ)).count (Sum.inr m) = 0 := List.count_eq_zero.2 fun h => by obtain ⟨a, _, h⟩ := List.mem_map.1 h; simp at h
    rw [row, List.count_append, e, List.count_cons]
    by_cases c : k = m
    · subst c; simp at i ⊢; omega
    · have : ¬ ((Sum.inr k : α ⊕ ℕ) == Sum.inr m) = true := by simp [c]
      rw [if_neg this]; split_ifs at i ⊢ <;> omega
lemma two_count {β : Type*} [BEq β] [LawfulBEq β] {a : β} : ∀ (l : List β) (i j : ℕ), i < j → l[i]? = some a → l[j]? = some a → 2 ≤ l.count a
  | [], i, j, _, h, _ => by simp at h
  | b :: l, 0, j+1, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
    have : 1 ≤ l.count b := List.one_le_count_iff.2 (List.mem_of_getElem? (by simpa using h2))
    rw [List.count_cons_self]; omega
  | b :: l, i+1, j+1, h, h1, h2 => (two_count l i j (by omega) (by simpa using h1) (by simpa using h2)).trans List.count_le_count_cons
/-- a separator stands at one position only -/
lemma sep_uniq [DecidableEq α] {S : List (List α)} {p q : ℤ} {k : ℕ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (h1 : letterAt (row 0 S) p = some (Sum.inr k)) (h2 : letterAt (row 0 S) q = some (Sum.inr k)) : p = q := by
  unfold letterAt at h1 h2
  have c := (row_count k S 0).trans (show _ ≤ 1 by simp)
  rcases lt_trichotomy p.toNat q.toNat with h | h | h
  · have := two_count _ _ _ h h1 h2; omega
  · omega
  · have := two_count _ _ _ h h2 h1; omega
lemma row_mem {m : ℕ} : ∀ (S : List (List α)) (k : ℕ), (Sum.inr m : α ⊕ ℕ) ∈ row k S → k ≤ m ∧ m < k + S.length
  | [], _, h => by simp [row] at h
  | W :: S, k, h => by
    rw [row, List.mem_append, List.mem_cons] at h
    rw [List.length_cons]
    rcases h with h | h | h
    · simp at h
    · have := Sum.inr.inj h; omega
    · have := row_mem S (k+1) h; omega
lemma big_mem {m : ℕ} : ∀ (T : List (List (α ⊕ ℕ))) (k : ℕ), k ≤ m → m < k + T.length → sep m ∈ big k T
  | [], k, h1, h2 => by simp at h2; omega
  | W :: T, k, h1, h2 => by
    rw [big, List.mem_append, List.mem_cons]
    rw [List.length_cons] at h2
    by_cases c : k = m
    · subst c; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (big_mem T (k+1) (by omega) (by omega)))
lemma tok_mem {σ : Type*} {l : σ → ℤ} {z : σ} : ∀ (T : List σ), (∀ c ∈ T, 0 < l c) → z ∈ T → ∀ a, ∃ p, a ≤ p ∧ Tok l a T p (p + l z) z
  | [], _, h, _ => by simp at h
  | c :: T, P, h, a => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, le_rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨p, h1, h2⟩ := tok_mem T (fun c hc => P c (List.mem_cons_of_mem _ hc)) h (a + l c)
      have := P c (by simp); exact ⟨p, by omega, Or.inr h2⟩
lemma big_len : ∀ (T : List (List (α ⊕ ℕ))) (k : ℕ), (big k T).length = (T.map List.length).sum + T.length
  | [], _ => rfl
  | W :: T, k => by rw [big, List.length_append, List.length_cons, big_len T, List.length_map, List.map_cons, List.sum_cons, List.length_cons]; ring
lemma row_len : ∀ (S : List (List α)) (k : ℕ), (row k S).length = (S.map List.length).sum + S.length
  | [], _ => rfl
  | W :: S, k => by rw [row, List.length_append, List.length_cons, row_len S, List.length_map, List.map_cons, List.sum_cons, List.length_cons]; ring
lemma excess_add {β : Type*} : ∀ (T : List (List β)), (∀ W ∈ T, W ≠ []) → excess T + T.length = (T.map List.length).sum
  | [], _ => rfl
  | W :: T, h => by
    have := excess_add T fun W hW => h W (List.mem_cons_of_mem _ hW)
    have := List.length_pos_iff.2 (h W (by simp))
    unfold excess at *; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]; omega
lemma BPE.ne [DecidableEq α] {S : List (List α)} {t : ℕ} {T : List (List (α ⊕ ℕ))} (h : BPE S t T) (hS : ∀ W ∈ S, W ≠ []) : ∀ W ∈ T, W ≠ [] := by
  induction h with
  | start => intro W hW; obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hW; simpa using hS U hU
  | @step t T x y _ _ _ ih =>
    intro W hW; obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hW
    have := ih U hU
    match U, this with
    | [a], _ => simp [rep]
    | a :: b :: U, _ => rw [rep]; split_ifs <;> simp
/-! ### The bound -/
lemma _root_.RP.Grammar.off_letter {β : Type*} (g : Grammar β) {v : g.V} {i : ℕ} {a : β} (h : (g.rhs v)[i]? = some (Sum.inl a)) : letterAt (g.exp v) (g.off v i) = some a ∧ g.off v (i+1) = g.off v i + 1 := by
  obtain ⟨hi, hu⟩ := List.getElem?_eq_some_iff.1 h
  have e := g.off_succ v hi
  rw [hu] at e
  refine ⟨?_, e⟩
  have sp : g.exp v = ((g.rhs v).take i).flatMap g.sym ++ ([a] ++ ((g.rhs v).drop (i+1)).flatMap g.sym) := by
    rw [g.exp_eq v]
    conv_lhs => rw [← List.take_append_drop i (g.rhs v), List.drop_eq_getElem_cons hi, List.flatMap_append, List.flatMap_cons, hu]
    rfl
  unfold letterAt Grammar.off
  rw [Int.toNat_natCast, sp, List.getElem?_append_right le_rfl]; simp
open scoped Classical in
theorem fit [DecidableEq α] (g : Grammar α) [DecidableEq g.V] {h : ℕ} (hh : ∀ v, g.rk v < h) (vs : List g.V) (v0 : vs ≠ []) (hS : ∀ W ∈ vs.map g.exp, W ≠ []) {t : ℕ} {T : List (List (α ⊕ ℕ))} (hT : BPE (vs.map g.exp) t T) :
    ∃ (w : ℤ → Option (α ⊕ ℕ)) (n : ℤ) (G0 : ℕ) (H : Run w n t) (B : Hier w n G0), n = (row 0 (vs.map g.exp)).length ∧ Deep B (h+2) ∧ Fit H B (2 * g.size) ∧ EX H B 0 = excess (vs.map g.exp) ∧ EX H B t = excess T := by
  obtain ⟨S, eS⟩ : ∃ S, S = vs.map g.exp := ⟨_, rfl⟩
  obtain ⟨Γ, eΓ⟩ : ∃ Γ, Γ = Gam g h hh vs := ⟨_, rfl⟩
  have sl : S.length = vs.length := by rw [eS, List.length_map]
  have m1 : 1 ≤ vs.length := List.length_pos_iff.2 v0
  have hs : Γ.exp Γ.start = row 0 S := by rw [eΓ, eS]; exact exp_none g hh vs
  have s0 : row 0 S ≠ [] := by rw [← List.length_pos_iff, row_len]; omega
  have hk : ∀ v, Γ.rk v < h+2 := by
    rw [eΓ]; rintro (_ | v | v)
    · exact Nat.lt_succ_self _
    · exact (hh v).trans (by omega)
    · show h < h+2; omega
  obtain ⟨B, φ, hB, b1, b2, b3, b4, b5, b6⟩ := Γ.hier4 hs s0 hk
  rw [← eS] at hT hS ⊢
  obtain ⟨hr, tl⟩ := hT.repair
  obtain ⟨hi, ei⟩ := hr.hist
  obtain ⟨H, hH⟩ := hi.run s0
  -- the rule of the root
  have R1 : ∀ (i : ℕ) (u : Γ.V), (Γ.rhs Γ.start)[i]? = some (Sum.inr u) → (∃ m : ℕ, (Γ.rhs Γ.start)[i+1]? = some (Sum.inl (Sum.inr m))) ∧ ∀ j : ℕ, i = j+1 → ∃ m : ℕ, (Γ.rhs Γ.start)[j]? = some (Sum.inl (Sum.inr m)) := by
    rw [eΓ]; intro i u h; exact (rr_inr vs 0 i u h).2
  have R2 : ∀ (i : ℕ) (a : α ⊕ ℕ), (Γ.rhs Γ.start)[i]? = some (Sum.inl a) → ∃ m, a = Sum.inr m := by rw [eΓ]; exact rr_inl vs 0
  have R3 : ∀ (i : ℕ) (u : Γ.V), (Γ.rhs Γ.start)[i]? = some (Sum.inr u) → ∀ o, Γ.At u o → ∃ i : ℕ, (Γ.rhs Γ.start)[i]? = some (Sum.inr u) ∧ o = Γ.off Γ.start i := by
    subst eΓ; intro i u h o ho
    obtain ⟨⟨v, rfl⟩, _⟩ := rr_inr vs 0 i u h; exact (at_top g hh vs ho).2 v rfl
  have len : (Γ.rhs Γ.start).length = 2 * vs.length := by rw [eΓ]; exact rr_len vs 0
  have jm : ∀ q, q ∈ B.joins B.root ↔ ∃ i < 2 * vs.length, Γ.off Γ.start i = q := by
    intro q; rw [← b1, b4, mem_image, len]; simp only [mem_range]
  have jn : ∀ q ∈ B.joins B.root, q = 0 ∨ ∃ σ m, 0 ≤ σ ∧ letterAt (row 0 S) σ = some (Sum.inr m) ∧ (q = σ ∨ q = σ+1) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := (jm q).1 hq
    rw [← len] at hi
    rcases hc : (Γ.rhs Γ.start)[i]'hi with a | u
    · have hc : (Γ.rhs Γ.start)[i]? = some (Sum.inl a) := by rw [List.getElem?_eq_getElem hi, hc]
      obtain ⟨m, rfl⟩ := R2 i a hc
      exact Or.inr ⟨_, m, Γ.off_nonneg _ _, by rw [← hs]; exact (Γ.off_letter hc).1, Or.inl rfl⟩
    · have hc : (Γ.rhs Γ.start)[i]? = some (Sum.inr u) := by rw [List.getElem?_eq_getElem hi, hc]
      rcases i with _ | i
      · left; exact Γ.off_zero _
      · obtain ⟨m, hm⟩ := (R1 _ u hc).2 i rfl
        obtain ⟨l1, l2⟩ := Γ.off_letter hm
        exact Or.inr ⟨_, m, Γ.off_nonneg _ _, by rw [← hs]; exact l1, Or.inr l2⟩
  have P0 := hi.pos t le_rfl
  have p2 : ∀ r ≤ t, ∀ q ∈ B.joins B.root, q ∈ H.C r := by
    intro r hr q hq
    rcases jn q hq with rfl | ⟨σ, m, σ0, hσ, e⟩
    · exact (H.ends hr).1
    refine H.anti hr le_rfl ?_
    have mm := row_mem S 0 (m := m) (List.mem_of_getElem? hσ)
    have sm : sep m ∈ hi.T t := by rw [ei]; exact big_mem T 0 mm.1 (by omega)
    obtain ⟨p, p0, tk⟩ := tok_mem (l := hi.l) (hi.T t) P0 sm 0
    have ee : hi.e (sep m) = [Sum.inr m] := by unfold Hist.e sep; exact E_inl _ _ _ _
    have l1 : hi.l (sep m) = 1 := by unfold Hist.l; rw [ee]; rfl
    rw [l1] at tk
    have wo := hi.word le_rfl tk
    rw [ee] at wo
    have lp : letterAt (row 0 S) p = some (Sum.inr m) := by
      unfold wd at wo; simpa using wo
    obtain rfl := sep_uniq p0 σ0 lp hσ
    have ad := tok_adj P0 tk
    rw [hH]
    rcases e with rfl | rfl
    · exact mem_coe.1 ad.1
    · exact mem_coe.1 ad.2.1
  have g1 : 1 ≤ g.size := by
    obtain ⟨v, vs', rfl⟩ := List.exists_cons_of_ne_nil v0
    have : g.exp v ≠ [] := hS _ (by rw [eS]; simp)
    have : 1 ≤ (g.rhs v).length := by
      rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff]; intro h; rw [Grammar.exp_eq, h] at this; exact this rfl
    exact this.trans (single_le_sum (f := fun v => (g.rhs v).length) (fun _ _ => Nat.zero_le _) (mem_univ v))
  have tot : ∀ f : B.V → ℕ, (∀ v, f (φ v) ≤ (Γ.rhs v).length) → ∑ v ∈ univ.erase B.root, f v ≤ 2 * g.size := by
    intro f hf
    have e1 : ∑ v ∈ univ.erase B.root, f v + f B.root = ∑ v : Γ.V, f (φ v) := by rw [sum_erase_add _ _ (mem_univ _)]; exact (Equiv.sum_comp φ f).symm
    rw [← b1] at e1 ⊢
    have e2 : ∑ v ∈ univ.erase (Γ.start), f (φ v) + f (φ Γ.start) = ∑ v : Γ.V, f (φ v) := sum_erase_add _ _ (mem_univ _)
    have e3 : ∑ v ∈ univ.erase (φ Γ.start), f v ≤ ∑ v ∈ univ.erase Γ.start, (Γ.rhs v).length := by
      rw [show ∑ v ∈ univ.erase (φ Γ.start), f v = ∑ v ∈ univ.erase (Γ.start), f (φ v) by omega]; exact sum_le_sum fun v _ => hf v
    refine e3.trans ?_
    have e4 : ∑ v ∈ univ.erase Γ.start, (Γ.rhs v).length + (Γ.rhs Γ.start).length = ∑ v, (Γ.rhs v).length := sum_erase_add _ _ (mem_univ _)
    have e5 : ∑ v, (Γ.rhs v).length = (Γ.rhs Γ.start).length + (g.size + ∑ v : g.V, (if (g.rhs v).length = 0 then 0 else 1)) := by
      subst eΓ
      unfold Grammar.size
      refine (Fintype.sum_option (α := g.V ⊕ g.V) fun v => ((Gam g h hh vs).rhs v).length).trans ?_
      rw [Fintype.sum_sum_type]
      congr 2
      · exact sum_congr rfl fun v _ => List.length_map _
      · refine sum_congr rfl fun v _ => ?_
        show (if (g.rhs v).length = 0 then [] else [Sum.inr (some (Sum.inl v))] : List ((α ⊕ ℕ) ⊕ Option (g.V ⊕ g.V))).length = _
        split_ifs <;> rfl
    have e6 : ∑ v : g.V, (if (g.rhs v).length = 0 then 0 else 1) ≤ g.size := sum_le_sum fun v _ => by split_ifs <;> omega
    omega
  have hF : Fit H B (2 * g.size) := by
    refine ⟨tot _ fun v => ?_, tot _ b6, by omega, ?_, p2, ?_⟩
    · rw [b4]; exact card_image_le.trans (card_range _).le
    · intro r hr x hx o ho
      rw [← b1] at hx
      obtain ⟨i, u, k1, rfl⟩ := (b5 _ _).1 hx
      obtain ⟨i, k2, rfl⟩ := R3 i u k1 o ((b3 _ _).1 ho)
      have i1 := (List.getElem?_eq_some_iff.1 k2).1
      obtain ⟨⟨m, k3⟩, _⟩ := R1 i u k2
      have i2 := (List.getElem?_eq_some_iff.1 k3).1
      rw [len] at i1 i2
      refine ⟨p2 r hr _ ((jm _).2 ⟨i, i1, rfl⟩), ?_⟩
      show _ + B.len (φ u) ∈ _
      rw [b2, ← (Γ.off_inr _ k2).1]; exact p2 r hr _ ((jm _).2 ⟨i+1, i2, rfl⟩)
    · rintro a p p0 a0 an per q hq ⟨q1, q2⟩
      rcases jn q hq with rfl | ⟨σ, m, σ0, hσ, e⟩
      · omega
      by_cases c : σ - a < 2*p
      · have := per (σ-a) (by omega) c
        rw [show a + (σ-a) = σ by ring, hσ] at this
        have := sep_uniq σ0 (by omega) hσ this.symm; omega
      · have := per (σ-a-p) (by omega) (by omega)
        rw [show a + (σ-a-p) + p = σ by ring, hσ] at this
        have := sep_uniq (by omega) σ0 this hσ; omega
  -- the number of cuts
  have step : ∀ i < 2 * vs.length, Γ.off Γ.start i < Γ.off Γ.start (i+1) := by
    intro i hi; rw [← len] at hi
    rcases hc : (Γ.rhs Γ.start)[i]'hi with a | u
    · have hc : (Γ.rhs Γ.start)[i]? = some (Sum.inl a) := by rw [List.getElem?_eq_getElem hi, hc]
      have := (Γ.off_letter hc).2; omega
    · have hc : (Γ.rhs Γ.start)[i]? = some (Sum.inr u) := by rw [List.getElem?_eq_getElem hi, hc]
      have e := (Γ.off_inr _ hc).1
      have : 0 < (Γ.exp u).length := by
        subst eΓ
        obtain ⟨⟨v, rfl⟩, _⟩ := rr_inr vs 0 i u hc
        rw [exp_top, List.length_map, List.length_pos_iff]
        refine hS _ ?_
        rw [eS]; refine List.mem_map_of_mem ?_
        exact rr_top vs 0 i v hc
      omega
  have mono : ∀ i j, i < j → j ≤ 2 * vs.length → Γ.off Γ.start i < Γ.off Γ.start j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro hj; exact step i (by omega)
    | succ j hj ih => intro hj'; exact (ih (by omega)).trans (step j (by omega))
  have last : Γ.off Γ.start (2 * vs.length) = (row 0 S).length := by rw [← len, Γ.off_end, hs]
  have cJ : ((B.joins B.root).filter fun q => 0 < q ∧ q < ((row 0 S).length : ℤ)).card = 2 * vs.length - 1 := by
    have : (B.joins B.root).filter (fun q => 0 < q ∧ q < ((row 0 S).length : ℤ)) = (Ico 1 (2 * vs.length)).image (Γ.off Γ.start) := by
      ext q; rw [mem_filter, jm, mem_image]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, h1, h2⟩
        refine ⟨i, mem_Ico.2 ⟨?_, hi⟩, rfl⟩
        rcases i with _ | i
        · rw [Γ.off_zero] at h1; omega
        · omega
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨h1, h2⟩ := mem_Ico.1 hi
        exact ⟨⟨i, h2, rfl⟩, by rw [← Γ.off_zero Γ.start]; exact mono 0 i (by omega) h2.le, by rw [← last]; exact mono i _ h2 le_rfl⟩
    rw [this, card_image_of_injOn, Nat.card_Ico]
    intro i hi j hj e
    have hi := mem_Ico.1 (mem_coe.1 hi); have hj := mem_Ico.1 (mem_coe.1 hj)
    rcases lt_trichotomy i j with c | c | c
    · have := mono i j c hj.2.le; have e : Γ.off Γ.start i = Γ.off Γ.start j := e; omega
    · exact c
    · have := mono j i c hi.2.le; have e : Γ.off Γ.start i = Γ.off Γ.start j := e; omega
  have cE : ∀ r ≤ t, H.E r + 1 = (hi.T r).length := by
    intro r hr
    have := H.card_two hr
    unfold Run.E
    rw [hH] at this ⊢
    unfold Hist.C at this ⊢
    rw [cu_card (hi.pos r hr)] at this ⊢; omega
  refine ⟨_, _, _, H, B, rfl, hB, hF, ?_, ?_⟩
  · have a1 := hF.split (Nat.zero_le t); rw [cJ] at a1
    have a2 := cE 0 (Nat.zero_le t); rw [hi.T0, List.length_map] at a2; have a4 := row_len S 0
    have a3 := excess_add S hS; omega
  · have a1 := hF.split le_rfl; rw [cJ] at a1
    have a2 := cE t le_rfl; rw [ei] at a2; have a4 := big_len T 0
    have a3 := excess_add T (hT.ne hS); omega
/-- **Byte-pair encoding of a list of words.** `S` is a list of nonempty words, `g` a grammar that has a variable for each of them, `h` bounds the ranks in `g`, and `N` is the total number of letters in `S`.
For every `k` there is a constant `C`, the same for all of them, such that the number of tokens beyond one per word after `t` merges is at most `C · (excess of S) · |g| ^ (k(k+1)/2) · (log N) ^ (k(k+5)/2) · h ^ k / t ^ k`. -/
theorem bpe_bound (k : ℕ) : ∃ C : ℝ, ∀ (α : Type) [DecidableEq α] (S : List (List α)) (_ : ∀ W ∈ S, W ≠ []) (g : Grammar α) (_ : ∀ W ∈ S, ∃ v, g.exp v = W) (h : ℕ) (_ : ∀ v, g.rk v < h) (t : ℕ) (T : List (List (α ⊕ ℕ))) (_ : BPE S t T),
    (t:ℝ)^k * excess T ≤ C * excess S * g.size^(k*(k+1)/2) * (Nat.log 2 (S.map List.length).sum + 6 : ℝ)^(k*(k+5)/2) * h^k := by
  refine ⟨2^k * csts k * 2^(k*(k+1)/2) * 2^(k*(k+5)/2) * 3^k, fun α _ S hS g hg h hh t T hT => ?_⟩
  classical
  have c1 := csts_pos k
  by_cases S0 : S = []
  · subst S0
    have := hT.repair.2
    obtain rfl := List.length_eq_zero_iff.1 (by simpa using this)
    simp [excess]
  obtain ⟨vs, rfl⟩ : ∃ vs : List g.V, S = vs.map g.exp := by
    clear hT hS S0
    induction S with
    | nil => exact ⟨[], rfl⟩
    | cons W S ih =>
      obtain ⟨vs, e⟩ := ih fun W hW => hg W (List.mem_cons_of_mem _ hW)
      obtain ⟨v, hv⟩ := hg W (by simp)
      exact ⟨v :: vs, by rw [List.map_cons, hv, e]⟩
  have v0 : vs ≠ [] := fun h => S0 (by rw [h]; rfl)
  obtain ⟨w, n, G0, H, B, en, hB, hF, x0, xt⟩ := fit g hh vs v0 hS hT
  obtain ⟨N, hN⟩ : ∃ N, N = ((vs.map g.exp).map List.length).sum := ⟨_, rfl⟩
  have exS := excess_add _ hS
  rw [List.length_map, ← hN] at exS
  have m1 : 1 ≤ vs.length := List.length_pos_iff.2 v0
  have nN : n.toNat ≤ N * 2 := by rw [en, row_len, ← hN, List.length_map, Int.toNat_natCast]; omega
  rw [← hN]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Nat.log 2 n.toNat + 6 := ⟨_, rfl⟩
  have L1 : Λ ≤ 2 * (Nat.log 2 N + 6) := by
    have a := Nat.log_mono_right (b := 2) nN
    rw [Nat.log_mul_base (by norm_num) (by omega)] at a
    have a : (Nat.log 2 n.toNat : ℝ) ≤ Nat.log 2 N + 1 := by exact_mod_cast a
    have : (0:ℝ) ≤ Nat.log 2 N := by positivity
    rw [hΛ]; linarith
  have L0 : 1 ≤ Λ := by have : (0:ℝ) ≤ Nat.log 2 n.toNat := by positivity
                        rw [hΛ]; linarith
  have h1 : 1 ≤ h := by obtain ⟨v, _, _⟩ := List.exists_cons_of_ne_nil v0; have := hh v; omega
  have ro := rounds hB hF (by omega : 1 ≤ h+2) hΛ k
  rw [x0] at ro
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = csts k * (excess (vs.map g.exp) * ((2 * g.size : ℕ):ℝ)^(k*(k+1)/2) * Λ^(k*(k+5)/2) * ((h+2 : ℕ):ℝ)^k) := ⟨_, rfl⟩
  have G1 : (1:ℝ) ≤ ((2 * g.size : ℕ):ℝ) := by exact_mod_cast hF.G1
  have H1 : (1:ℝ) ≤ ((h+2 : ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ h+2)
  have e0 : (0:ℝ) ≤ excess (vs.map g.exp) := by positivity
  have A0 : (excess (vs.map g.exp) : ℝ) ≤ A := by
    have p1 := one_le_pow₀ (n := k*(k+1)/2) G1; have p2 := one_le_pow₀ (n := k*(k+5)/2) L0; have p3 := one_le_pow₀ (n := k) H1
    have p := one_le_mul_of_one_le_of_one_le c1 (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le p1 p2) p3)
    rw [hA]
    calc _ = (excess (vs.map g.exp) : ℝ) * 1 := by ring
      _ ≤ (excess (vs.map g.exp) : ℝ) * _ := mul_le_mul_of_nonneg_left p e0
      _ = _ := by ring
  have xm : ∀ i ≤ t, (excess T : ℝ) ≤ EX H B i := fun i hi => by
    have := hF.sum_f hi le_rfl; exact_mod_cast (by omega : excess T ≤ EX H B i)
  have x0' := xm 0 (Nat.zero_le t)
  rw [x0] at x0'
  have T0 : (0:ℝ) ≤ excess T := by positivity
  have pk : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have A00 : 0 ≤ A := e0.trans A0
  have main : (t:ℝ)^k * excess T ≤ 2^k * A := by
    by_cases c : t ≤ 1
    · have : (t:ℝ)^k ≤ 1 := pow_le_one₀ (by positivity) (by exact_mod_cast c)
      calc _ ≤ 1 * (excess T : ℝ) := mul_le_mul_of_nonneg_right this T0
        _ ≤ 1 * A := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right pk A00
    · push Not at c
      have r := ro (t-1) (by omega)
      rw [← hA] at r
      have b1 : (t:ℝ) ≤ 2 * ((t-1 : ℕ):ℝ) := by exact_mod_cast (by omega : t ≤ 2 * (t-1))
      have b2 := pow_le_pow_left₀ (by positivity) b1 k
      calc _ ≤ (2 * ((t-1 : ℕ):ℝ))^k * EX H B (t-1) := mul_le_mul b2 (xm _ (by omega)) T0 (by positivity)
        _ = 2^k * (((t-1 : ℕ):ℝ)^k * EX H B (t-1)) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left r (by positivity)
  refine main.trans ?_
  have h3 : ((h+2 : ℕ):ℝ) ≤ 3 * h := by exact_mod_cast (by omega : h+2 ≤ 3*h)
  rw [hA]
  calc _ ≤ 2^k * (csts k * (excess (vs.map g.exp) * (2 * (g.size:ℝ))^(k*(k+1)/2) * (2 * (Nat.log 2 N + 6 : ℝ))^(k*(k+5)/2) * (3 * (h:ℝ))^k)) := by
        push_cast at h3 ⊢
        gcongr
    _ = _ := by rw [mul_pow, mul_pow, mul_pow]; ring
end RP.Li
