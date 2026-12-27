import RePairBound.Algorithm

/-! Definition of straight-line grammars and the theorem. -/

open Finset
set_option linter.all false
namespace RP
variable {α : Type*}
/-- a straight-line grammar: one rule for each variable, no cycles (`rk`), a start variable -/
structure Grammar (α : Type*) where
  V : Type
  fin : Fintype V
  rhs : V → List (α ⊕ V)
  rk : V → ℕ
  acyclic : ∀ v u, Sum.inr u ∈ rhs v → rk u < rk v
  start : V
attribute [instance] Grammar.fin
namespace Grammar
variable (g : Grammar α)
/-- total length of the right-hand sides -/
def size : ℕ := ∑ v, (g.rhs v).length
/-- the word produced by a variable -/
def exp (v : g.V) : List α := ((g.rhs v).attach.map fun c => match c with
  | ⟨Sum.inl a, _⟩ => [a]
  | ⟨Sum.inr u, h⟩ => exp u).flatten
termination_by g.rk v
decreasing_by exact g.acyclic v u h
/-- the word of a symbol -/
def sym : α ⊕ g.V → List α := Sum.elim (fun a => [a]) g.exp
lemma exp_eq (v : g.V) : g.exp v = (g.rhs v).flatMap g.sym := by
  rw [exp, List.flatMap, ← List.attach_map_val (l := g.rhs v)]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rcases c with ⟨a | u, h⟩ <;> rfl
/-- offset of the `i`-th symbol in the word of `v` -/
def off (v : g.V) (i : ℕ) : ℤ := (((g.rhs v).take i).flatMap g.sym).length
lemma off_zero (v : g.V) : g.off v 0 = 0 := by simp [off]
lemma off_end (v : g.V) : g.off v (g.rhs v).length = (g.exp v).length := by rw [off, List.take_length, ← exp_eq]
lemma off_succ (v : g.V) {i : ℕ} (hi : i < (g.rhs v).length) : g.off v (i+1) = g.off v i + (g.sym (g.rhs v)[i]).length := by
  unfold off; rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.length_append]; simp
lemma off_nonneg (v : g.V) (i : ℕ) : 0 ≤ g.off v i := by unfold off; positivity
/-- positions of the copies of `v` in the expansion of the start variable -/
inductive At : g.V → ℤ → Prop
  | root : At g.start 0
  | child {v u : g.V} {o : ℤ} {i : ℕ} : At v o → (g.rhs v)[i]? = some (Sum.inr u) → At u (o + g.off v i)
lemma at_word {s : List α} (hs : g.exp g.start = s) {v : g.V} {o : ℤ} (h : g.At v o) : 0 ≤ o ∧ o + (g.exp v).length ≤ s.length ∧ ∀ k : ℕ, k < (g.exp v).length → letterAt s (o+k) = (g.exp v)[k]? := by
  induction h with
  | root => refine ⟨le_rfl, by rw [hs]; omega, fun k hk => by rw [hs]; unfold letterAt; simp⟩
  | @child v u o i _ hu ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨hi, hu'⟩ := List.getElem?_eq_some_iff.1 hu
    have e := g.off_succ v hi
    rw [hu'] at e
    have e2 : (g.sym (Sum.inr u)) = g.exp u := rfl
    rw [e2] at e
    have sp : g.exp v = ((g.rhs v).take i).flatMap g.sym ++ (g.exp u ++ ((g.rhs v).drop (i+1)).flatMap g.sym) := by
      rw [exp_eq g v]
      conv_lhs => rw [← List.take_append_drop i (g.rhs v), List.drop_eq_getElem_cons hi, List.flatMap_append, List.flatMap_cons, hu']
      rfl
    have len : (g.exp v).length = (((g.rhs v).take i).flatMap g.sym).length + ((g.exp u).length + (((g.rhs v).drop (i+1)).flatMap g.sym).length) := by
      conv_lhs => rw [sp]
      rw [List.length_append, List.length_append]
    have o0 : g.off v i = ((((g.rhs v).take i).flatMap g.sym).length : ℤ) := rfl
    refine ⟨by omega, by omega, fun k hk => ?_⟩
    have := h3 ((((g.rhs v).take i).flatMap g.sym).length + k) (by omega)
    rw [show o + g.off v i + k = o + (((((g.rhs v).take i).flatMap g.sym).length + k : ℕ) : ℤ) by rw [o0]; push_cast; ring, this]
    conv_lhs => rw [sp]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hk]
/-- a grammar in the model of cuts -/
theorem hier {s : List α} (hs : g.exp g.start = s) (s0 : s ≠ []) : Nonempty (Hier (letterAt s) (s.length) g.size) := by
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
  refine ⟨⟨g.V, g.fin, fun v => (g.exp v).length, fun v => {o | g.At v o}, g.start, J, F, g.rk, At.root, by rw [hs], ?_, ?_, ?_, ?_, ?_, ?_, g1⟩⟩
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
end Grammar
/-- **Theorem 1 of the paper, pair rule.** `g` is any grammar for the word `s`. When Re-Pair stops (no pair has two disjoint matches), the size of its grammar,
two for each new symbol plus the length of the remaining row, is at most `8001 · |g| · n^(2/5) · (1 + ⌊log₂ n⌋)^(4/5)`. -/
theorem re_pair_ratio [DecidableEq α] {s : List α} (s0 : s ≠ []) (g : Grammar α) (hg : g.exp g.start = s) {t : ℕ} {T : List (α ⊕ ℕ)} (h : RePair s t T) (stop : ∀ u v, cnt u v T ≤ 1) :
    ((2 * t + T.length : ℕ) : ℝ) ≤ 8001 * g.size * (s.length : ℝ)^(2/5:ℝ) * (1 + Nat.log 2 s.length : ℝ)^(4/5:ℝ) := by
  obtain ⟨h0, rfl⟩ := h.hist
  obtain ⟨R, tR, h1, e1, e2⟩ := Hist.full _ t h0 le_rfl
  rw [← e1] at stop ⊢
  obtain ⟨H, hH⟩ := h1.run s0
  obtain ⟨B⟩ := g.hier hg s0
  have M := steps_le H B
  have E1 : ∀ i ≤ R, (h1.T i).length = H.E i + 1 := by
    intro i hi
    have := H.card_two hi
    unfold Run.E
    rw [hH] at this ⊢
    unfold Hist.C at this ⊢
    rw [cu_card (h1.pos i hi)] at this ⊢; omega
  have f1 : ∀ i ∈ Ico t R, H.f i ≤ 1 := by
    intro i hi
    obtain ⟨i1, i2⟩ := mem_Ico.1 hi
    refine (H.f_anti i1 i2).trans ?_
    have tR' : t < R := by omega
    have hz := h1.l_new tR'
    have m := cnt_mem _ (h1.p1 t tR')
    unfold Run.f; rw [hH, hH]; unfold Hist.C; rw [h1.st t tR', rep_removed hz (h1.pos t tR) (by rw [hz]; have := h1.pos t tR _ m.1; have := h1.pos t tR _ m.2; omega) 0]
    exact stop _ _
  have S := H.sum_f tR le_rfl
  have S2 : ∑ r ∈ Ico t R, H.f r ≤ R - t := by
    have := sum_le_card_nsmul _ _ 1 f1; rwa [Nat.card_Ico, smul_eq_mul, mul_one] at this
  have a1 := E1 t tR; have a2 := E1 R le_rfl
  have tot : 2 * t + (h1.T t).length ≤ 2 * R + 1 := by omega
  have tot' : ((2 * t + (h1.T t).length : ℕ) : ℝ) ≤ 2 * R + 1 := by exact_mod_cast tot
  have n1 : (1:ℝ) ≤ s.length := by exact_mod_cast List.length_pos_iff.2 s0
  have b1 := Real.one_le_rpow n1 (show (0:ℝ) ≤ 2/5 by norm_num)
  have b2 := Real.one_le_rpow (show (1:ℝ) ≤ 1 + Nat.log 2 s.length by have : (0:ℝ) ≤ Nat.log 2 s.length := by positivity
                                                                      linarith) (show (0:ℝ) ≤ 4/5 by norm_num)
  have b3 : (1:ℝ) ≤ g.size := by exact_mod_cast B.G1
  have b := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b3 b1) b2
  rw [Int.toNat_natCast, Int.cast_natCast, add_comm (Nat.log 2 s.length : ℝ) 1] at M
  linarith
/-- there is always a run that stops, so the theorem is not empty -/
theorem re_pair_stops [DecidableEq α] (s : List α) : ∃ t T, RePair s t T ∧ ∀ u v, cnt u v T ≤ 1 := by
  obtain ⟨h0, _⟩ := (RePair.start (s := s)).hist
  obtain ⟨R, _, h, _, e⟩ := Hist.full _ 0 h0 le_rfl
  have : ∀ t ≤ R, RePair s t (h.T t) := by
    intro t; induction t with
    | zero => intro _; rw [h.T0]; exact RePair.start
    | succ t ih => intro ht; rw [h.st t (by omega)]; exact RePair.step _ _ (ih (by omega)) (h.p1 t (by omega)) (h.mx t (by omega))
  exact ⟨R, h.T R, this R le_rfl, fun u v => (cnt_le u v _).trans e⟩
end RP
