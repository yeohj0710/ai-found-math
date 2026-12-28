import RePairBound.Steps
import RePairBound.Main

/-! Depth of a grammar and the theorem with exponent 1/3. -/

open Finset
set_option linter.all false
namespace RP
variable {α : Type*}
namespace Grammar
variable (g : Grammar α)
/-- one step down in the derivation tree, towards the letter at position `z` -/
def St (z : ℤ) (a b : g.V × ℤ) : Prop := (∃ i, (g.rhs a.1)[i]? = some (Sum.inr b.1) ∧ b.2 = a.2 + g.off a.1 i) ∧ b.2 ≤ z ∧ z < b.2 + (g.exp b.1).length
lemma off_mono (v : g.V) {i i' : ℕ} (hi : i ≤ i') : g.off v i ≤ g.off v i' := by
  unfold off
  have : ((g.rhs v).take i).flatMap g.sym <+: ((g.rhs v).take i').flatMap g.sym := by
    have e : (g.rhs v).take i = ((g.rhs v).take i').take i := by rw [List.take_take, min_eq_left hi]
    rw [e]
    nth_rw 2 [← List.take_append_drop i ((g.rhs v).take i')]
    rw [List.flatMap_append]; exact List.prefix_append _ _
  exact_mod_cast this.length_le
lemma off_inr (v : g.V) {i : ℕ} {u : g.V} (hu : (g.rhs v)[i]? = some (Sum.inr u)) : g.off v (i+1) = g.off v i + (g.exp u).length ∧ g.off v (i+1) ≤ (g.exp v).length := by
  obtain ⟨hi, hu'⟩ := List.getElem?_eq_some_iff.1 hu
  have e := g.off_succ v hi
  rw [hu'] at e
  exact ⟨e, by rw [← off_end]; exact g.off_mono v hi⟩
lemma st_up {z : ℤ} {a b : g.V × ℤ} (h : g.St z a b) : a.2 ≤ z ∧ z < a.2 + (g.exp a.1).length := by
  obtain ⟨⟨i, h1, h2⟩, h3, h4⟩ := h
  obtain ⟨e1, e2⟩ := g.off_inr a.1 h1
  have := g.off_nonneg a.1 i; omega
lemma st_rk {z : ℤ} {a b : g.V × ℤ} (h : g.St z a b) : g.rk b.1 < g.rk a.1 := by
  obtain ⟨⟨i, h1, _⟩, _⟩ := h
  obtain ⟨hi, hu⟩ := List.getElem?_eq_some_iff.1 h1
  exact g.acyclic _ _ (hu ▸ List.getElem_mem hi)
lemma st_uniq {z : ℤ} : Relator.RightUnique (g.St z) := by
  rintro ⟨v, o⟩ ⟨u, p⟩ ⟨u', p'⟩ ⟨⟨i, h1, h2⟩, h3, h4⟩ ⟨⟨i', h1', h2'⟩, h3', h4'⟩
  simp only at h1 h2 h3 h4 h1' h2' h3' h4'
  obtain ⟨e1, _⟩ := g.off_inr v h1; obtain ⟨e1', _⟩ := g.off_inr v h1'
  rcases lt_trichotomy i i' with h | h | h
  · have := g.off_mono v (show i+1 ≤ i' by omega); omega
  · subst h; rw [h1] at h1'; simp only [Option.some.injEq, Sum.inr.injEq] at h1'; subst h1'; rw [h2, h2']
  · have := g.off_mono v (show i'+1 ≤ i by omega); omega
/-- every copy that contains position `z` lies on the path from the root to this letter -/
lemma reach {z : ℤ} {v : g.V} {o : ℤ} (h : g.At v o) (h1 : o ≤ z) (h2 : z < o + (g.exp v).length) : Relation.ReflTransGen (g.St z) (g.start, 0) (v, o) := by
  induction h with
  | root => exact Relation.ReflTransGen.refl
  | @child v u o i _ hu ih =>
    have s : g.St z (v, o) (u, o + g.off v i) := ⟨⟨i, hu, rfl⟩, h1, h2⟩
    have := g.st_up s
    exact (ih this.1 this.2).tail s
lemma rtg_rk {z : ℤ} {a b : g.V × ℤ} (h : Relation.ReflTransGen (g.St z) a b) : a = b ∨ g.rk b.1 < g.rk a.1 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    have := g.st_rk h
    rcases ih with rfl | ih
    · exact Or.inr this
    · exact Or.inr (this.trans ih)
lemma node_eq {z : ℤ} {r a b : g.V × ℤ} (ha : Relation.ReflTransGen (g.St z) r a) (hb : Relation.ReflTransGen (g.St z) r b) (e : g.rk a.1 = g.rk b.1) : a = b := by
  rcases Relation.ReflTransGen.total_of_right_unique g.st_uniq ha hb with h | h
  · rcases g.rtg_rk h with h | h
    · exact h
    · omega
  · rcases g.rtg_rk h with h | h
    · exact h.symm
    · omega
/-- a copy has one parent -/
lemma par1 {z : ℤ} {r a b c : g.V × ℤ} (ha : Relation.ReflTransGen (g.St z) r a) (hb : Relation.ReflTransGen (g.St z) r b) (sa : g.St z a c) (sb : g.St z b c) : a = b := by
  have key : ∀ {a b}, Relation.ReflTransGen (g.St z) a b → g.St z a c → g.St z b c → a = b := by
    intro a b h sa sb
    rcases h.cases_head with h | ⟨x, h1, h2⟩
    · exact h
    · obtain rfl := g.st_uniq h1 sa
      have := g.st_rk sb
      rcases g.rtg_rk h2 with h | h
      · rw [h] at this; omega
      · omega
  rcases Relation.ReflTransGen.total_of_right_unique g.st_uniq ha hb with h | h
  · exact key h sa sb
  · exact (key h sb sa).symm
/-- a grammar in the model of cuts, with its depth -/
theorem hier3 {s : List α} (hs : g.exp g.start = s) (s0 : s ≠ []) {h : ℕ} (hh : ∀ v, g.rk v < h) : ∃ B : Hier (letterAt s) (s.length) g.size, Deep B h := by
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
  refine ⟨⟨g.V, g.fin, fun v => (g.exp v).length, fun v => {o | g.At v o}, g.start, J, F, g.rk, At.root, by rw [hs], ?_, ?_, ?_, ?_, ?_, ?_, g1⟩, ?_⟩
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
end Grammar
/-- **Re-Pair within `n^(1/3)`, up to logarithms and the depth of the grammar.** `g` is any grammar for the word `s` and every rank is less than `h` (take the height of a variable as its rank).
When Re-Pair stops, the size of its grammar is at most `416201 · |g| · n^(1/3) · (6 + ⌊log₂ n⌋)^(7/3) · h^(2/3)`. -/
theorem re_pair_third [DecidableEq α] {s : List α} (s0 : s ≠ []) (g : Grammar α) (hg : g.exp g.start = s) {t : ℕ} {T : List (α ⊕ ℕ)} (hr : RePair s t T) (stop : ∀ u v, cnt u v T ≤ 1)
    {h : ℕ} (hh : ∀ v, g.rk v < h) :
    ((2 * t + T.length : ℕ) : ℝ) ≤ 416201 * g.size * (s.length : ℝ)^(1/3:ℝ) * (Nat.log 2 s.length + 6 : ℝ)^(7/3:ℝ) * (h : ℝ)^(2/3:ℝ) := by
  obtain ⟨h0, rfl⟩ := hr.hist
  obtain ⟨R, tR, h1, e1, e2⟩ := Hist.full _ t h0 le_rfl
  rw [← e1] at stop ⊢
  obtain ⟨H, hH⟩ := h1.run s0
  obtain ⟨B, hB⟩ := g.hier3 hg s0 hh
  have hp : 1 ≤ h := by have := hh g.start; omega
  have M := steps3 hB H hp rfl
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
  have b1 := Real.one_le_rpow n1 (show (0:ℝ) ≤ 1/3 by norm_num)
  have b2 := Real.one_le_rpow (show (1:ℝ) ≤ Nat.log 2 s.length + 6 by have : (0:ℝ) ≤ Nat.log 2 s.length := by positivity
                                                                      linarith) (show (0:ℝ) ≤ 7/3 by norm_num)
  have b4 := Real.one_le_rpow (show (1:ℝ) ≤ h by exact_mod_cast hp) (show (0:ℝ) ≤ 2/3 by norm_num)
  have b3 : (1:ℝ) ≤ g.size := by exact_mod_cast B.G1
  have b := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b3 b1) b2) b4
  rw [Int.toNat_natCast, Int.cast_natCast] at M
  linarith
end RP
