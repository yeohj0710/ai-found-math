import RePairBound.Depth.Main
import RePairBound.Lists.Counts
import RePairBound.Substring

/-! The same for the rule that replaces a most frequent substring and for lists of words. -/

open Finset
set_option linter.all false
namespace RP.Bal
/-- the bounds for every power `k` for the rule that replaces a most frequent substring, for any grammar -/
theorem block_all (k : ℕ) : ∃ C : ℝ, ∀ (α : Type) [DecidableEq α] (s : List α) (_ : s ≠ []) (g : Grammar α) (_ : g.exp g.start = s) (m : ℕ) (T : List (α ⊕ ℕ)) (_ : Block s m T) (_ : ∀ P, 2 ≤ P.length → blockCnt P T ≤ 1),
    ((m + T.length : ℕ) : ℝ)^(k+1) ≤ C * s.length * g.size^(k*(k+1)/2) * (Nat.log 2 s.length + 6 : ℝ)^(k*(k+5)/2 + 2*k) := by
  obtain ⟨C, hC⟩ := RP.block_all k
  refine ⟨|C| * 12^(k*(k+1)/2) * 4^k, fun α _ s s0 g hg m T hr stop => ?_⟩
  obtain ⟨g', h1, h2, h3⟩ := shallow s0 g hg
  exact free (by positivity) (by positivity) (by exact_mod_cast h2) (hC α s s0 g' h1 m T hr stop _ h3)
/-! ### Several words -/
section
variable {α : Type} (g : Grammar α) (U : List g.V)
/-- a start rule that lists the variables in `U` -/
@[reducible] def lst : Grammar α where
  V := Option g.V
  fin := inferInstance
  rhs := fun v => match v with
    | none => U.map fun v => Sum.inr (some v)
    | some v => (g.rhs v).map (Sum.map id some)
  rk := fun v => match v with
    | none => ∑ v, g.rk v + 1
    | some v => g.rk v
  start := none
  acyclic := by
    rintro (_ | v) u hu
    · obtain ⟨v, _, e⟩ := List.mem_map.1 hu
      simp only [Sum.inr.injEq] at e; subst e
      exact Nat.lt_succ_of_le (single_le_sum (f := g.rk) (fun _ _ => Nat.zero_le _) (mem_univ v))
    · obtain ⟨c, hc, e⟩ := List.mem_map.1 hu
      rcases c with a | c
      · simp at e
      · simp only [Sum.map_inr, Sum.inr.injEq] at e; subst e; exact g.acyclic v c hc
lemma lst_some : ∀ (n : ℕ) (v : g.V), g.rk v = n → (lst g U).exp (some v) = g.exp v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    rw [Grammar.exp_eq (lst g U), Grammar.exp_eq g v]
    show ((g.rhs v).map (Sum.map id some)).flatMap _ = _
    rw [List.flatMap_map]
    refine List.flatMap_congr fun c hc => ?_
    rcases c with a | u
    · rfl
    · exact ih _ (by have := g.acyclic v u hc; omega) u rfl
lemma lst_none : (lst g U).exp none = U.flatMap g.exp := by
  rw [Grammar.exp_eq (lst g U)]; show (U.map fun v => Sum.inr (some v)).flatMap _ = _
  rw [List.flatMap_map]; exact List.flatMap_congr fun v _ => lst_some g U _ v rfl
lemma lst_size : (lst g U).size = U.length + g.size := by
  unfold Grammar.size
  refine (Fintype.sum_option (α := g.V) fun v => ((lst g U).rhs v).length).trans ?_
  congr 1
  · exact List.length_map _
  · exact sum_congr rfl fun v _ => List.length_map _
end
/-- one rule for each word -/
@[reducible] def many {α : Type} (S : List (List α)) (h : 0 < S.length) : Grammar α where
  V := Fin S.length
  fin := inferInstance
  rhs := fun i => S[i].map Sum.inl
  rk := fun _ => 0
  acyclic := fun v u h => by simp at h
  start := ⟨0, h⟩
lemma many_exp {α : Type} (S : List (List α)) (h : 0 < S.length) (i : Fin S.length) : (many S h).exp i = S[i] := by
  rw [Grammar.exp_eq (many S h)]; show (S[i].map Sum.inl).flatMap _ = S[i]
  rw [List.flatMap_map]; exact (List.flatMap_congr (g := fun a => [a]) fun _ _ => rfl).trans (by simp)
lemma many_size {α : Type} (S : List (List α)) (h : 0 < S.length) : (many S h).size = (S.map List.length).sum := by
  unfold Grammar.size
  rw [← Fin.sum_univ_fun_getElem S List.length]
  exact sum_congr rfl fun i _ => List.length_map _
/-- balancing for a list of words -/
theorem shallow_list {α : Type} {S : List (List α)} (S0 : S ≠ []) (hS : ∀ W ∈ S, W ≠ []) (g : Grammar α) (hg : ∀ W ∈ S, ∃ v, g.exp v = W) :
    ∃ g' : Grammar α, (∀ W ∈ S, ∃ v, g'.exp v = W) ∧ g'.size ≤ 24 * g.size ∧ ∀ v, g'.rk v < 8 * (Nat.log 2 (S.map List.length).sum + 6)^2 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = (S.map List.length).sum := ⟨_, rfl⟩
  rw [← hN]
  by_cases c : g.size ≤ N
  · obtain ⟨U, hU⟩ : ∃ U, U = (univ.filter fun v => g.exp v ∈ S).toList := ⟨_, rfl⟩
    have mU : ∀ v, v ∈ U ↔ g.exp v ∈ S := fun v => by rw [hU, mem_toList, mem_filter]; simp
    have lU : U.length ≤ g.size := by
      rw [hU, length_toList, card_eq_sum_ones]; unfold Grammar.size
      refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
      rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff]; intro h; exact hS _ (mem_filter.1 hv).2 (by rw [Grammar.exp_eq, h]; rfl)
    have wl : ∀ v ∈ U, (g.exp v).length ≤ N := fun v hv => by
      rw [hN]; exact List.le_sum_of_mem (List.mem_map_of_mem ((mU v).1 hv))
    have nl : (U.flatMap g.exp).length ≤ N * N := by
      rw [List.length_flatMap]
      refine (List.sum_le_card_nsmul _ N fun x hx => ?_).trans ?_
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx; exact wl v hv
      · rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ (lU.trans c)
    have ne : (lst g U).exp (lst g U).start ≠ [] := by
      show (lst g U).exp none ≠ []
      rw [lst_none]
      obtain ⟨W, hW⟩ := List.exists_mem_of_ne_nil _ S0
      obtain ⟨v, rfl⟩ := hg W hW
      intro h; exact hS _ hW (List.flatMap_eq_nil_iff.1 h v ((mU v).2 hW))
    obtain ⟨h1, h2, h3⟩ := balance (g := lst g U) ne
    refine ⟨bal (lst g U), fun W hW => ?_, ?_, fun v => (h3 v).trans_le ?_⟩
    · obtain ⟨v, rfl⟩ := hg W hW
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((mU v).2 hW)
      have r : ((lst g U).rhs none)[i]? = some (Sum.inr (some v)) := by show (U.map fun v => Sum.inr (some v))[i]? = _; rw [List.getElem?_map, hi]; rfl
      have G : Good (lst g U) (some v) := ⟨⟨_, Grammar.At.child Grammar.At.root r⟩, by rw [lst_some g U _ v rfl]; exact hS _ hW⟩
      refine ⟨(some v, 0), ?_⟩
      rw [bal_exp _ _ rfl]; unfold val; rw [if_pos G]; exact lst_some g U _ v rfl
    · rw [lst_size] at h2; omega
    · have N0 : 1 ≤ N := by
        obtain ⟨W, hW⟩ := List.exists_mem_of_ne_nil _ S0
        have := List.length_pos_iff.2 (hS W hW); have : W.length ≤ N := by rw [hN]; exact List.le_sum_of_mem (List.mem_map_of_mem hW)
        omega
      have a : Nat.log 2 (lst g U).size ≤ Nat.log 2 N + 1 := by
        rw [lst_size, ← Nat.log_mul_base (by norm_num) (by omega)]; exact Nat.log_mono_right (by omega)
      have b : Nat.log 2 (((lst g U).exp (lst g U).start).length + 1) ≤ 2 * Nat.log 2 N + 2 := by
        have q := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
        have q2 : N * N < 2^(2 * Nat.log 2 N + 2) := by
          calc N * N < 2^(Nat.log 2 N).succ * 2^(Nat.log 2 N).succ := Nat.mul_lt_mul_of_lt_of_lt q q
            _ = _ := by rw [← pow_add]; congr 1; omega
        have q3 : ((lst g U).exp (lst g U).start).length ≤ N * N := by show ((lst g U).exp none).length ≤ _; rw [lst_none]; exact nl
        calc _ ≤ Nat.log 2 (2^(2 * Nat.log 2 N + 2)) := Nat.log_mono_right (by omega)
          _ = _ := Nat.log_pow (by norm_num) _
      calc _ ≤ (2 * (Nat.log 2 N + 1) + 6) * (2 * (2 * Nat.log 2 N + 2) + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ _ := by nlinarith
  · push Not at c
    have l0 := List.length_pos_iff.2 S0
    refine ⟨many S l0, fun W hW => ?_, by rw [many_size]; omega, fun v => ?_⟩
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hW
      exact ⟨⟨i, hi⟩, (many_exp S l0 ⟨i, hi⟩).trans e⟩
    · show 0 < _; positivity
/-- byte-pair encoding on a list in which words may repeat, for any grammar -/
theorem bpe_bound (k : ℕ) : ∃ C : ℝ, ∀ (α : Type) [DecidableEq α] (S : List (List α)) (_ : ∀ W ∈ S, W ≠ []) (g : Grammar α) (_ : ∀ W ∈ S, ∃ v, g.exp v = W) (t : ℕ) (T : List (List (α ⊕ ℕ))) (_ : Li.BPE S t T),
    (t:ℝ)^k * Li.excess T ≤ C * Li.excess S * g.size^(k*(k+1)/2) * (Nat.log 2 (S.map List.length).sum + 6 : ℝ)^(k*(k+5)/2 + 2*k) := by
  obtain ⟨C, hC⟩ := Li.bpe_bound k
  refine ⟨|C| * 24^(k*(k+1)/2) * 8^k, fun α _ S hS g hg t T hT => ?_⟩
  by_cases S0 : S = []
  · subst S0
    have := hT.repair.2
    obtain rfl := List.length_eq_zero_iff.1 (by simpa using this)
    simp [Li.excess]
  obtain ⟨g', h1, h2, h3⟩ := shallow_list S0 hS g hg
  have h2 : (g'.size : ℝ) ≤ 24 * g.size := by exact_mod_cast h2
  refine (hC α S hS g' h1 _ h3 t T hT).trans ?_
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 (S.map List.length).sum := ⟨_, rfl⟩
  rw [← hl]
  calc _ ≤ |C| * Li.excess S * (24 * (g.size:ℝ))^(k*(k+1)/2) * (l + 6 : ℝ)^(k*(k+5)/2) * ((8 * (l + 6)^2 : ℕ) : ℝ)^k := by
        gcongr; exact le_abs_self C
    _ = _ := by push_cast; rw [mul_pow, mul_pow, ← pow_mul, pow_add]; ring
/-- **Byte-pair encoding on a list of words with counts**, for any grammar and with no cited theorem -/
theorem bpe_counts (k : ℕ) : ∃ C : ℝ, ∀ (α : Type) [DecidableEq α] (S : List (ℕ × List α)) (_ : ∀ p ∈ S, p.2 ≠ []) (g : Grammar α) (_ : ∀ p ∈ S, ∃ v, g.exp v = p.2) (t : ℕ) (T : List (ℕ × List (α ⊕ ℕ))) (_ : Li.WBPE S t T),
    (t:ℝ)^k * ((T.map fun p => p.1 * (p.2.length - 1)).sum : ℕ) ≤ C * ((S.map fun p => p.1 * (p.2.length - 1)).sum : ℕ) * g.size^(k*(k+1)/2) * (Nat.log 2 (S.map fun p => p.1 * p.2.length).sum + 6 : ℝ)^(k*(k+5)/2 + 2*k) := by
  obtain ⟨C, hC⟩ := bpe_bound k
  refine ⟨C, fun α _ S hS g hg t T hT => ?_⟩
  have mem : ∀ W ∈ Li.wlist S, ∃ p ∈ S, p.2 = W := fun W hW => by
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 hW; exact ⟨p, hp, (List.eq_of_mem_replicate h).symm⟩
  have := hC α (Li.wlist S) (fun W hW => by obtain ⟨p, hp, rfl⟩ := mem W hW; exact hS p hp) g (fun W hW => by obtain ⟨p, hp, rfl⟩ := mem W hW; exact hg p hp) t (Li.wlist T) hT.bpe
  unfold Li.excess at this
  rwa [Li.wlist_sum, Li.wlist_sum, Li.wlist_sum] at this
end RP.Bal
