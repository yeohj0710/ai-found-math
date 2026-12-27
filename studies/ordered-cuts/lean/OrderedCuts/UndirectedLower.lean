import OrderedCuts.UndirectedUpper
import OrderedCuts.Decoding

/-! The graph for the undirected lower bound. -/

open Finset
set_option linter.all false
open scoped Classical
namespace OrderedCuts
/-- vertices: multisets, sources and sinks -/
inductive VT (k : ℕ) : Type
  | mid (S : Multiset ℕ)
  | src (i : Fin k)
  | snk (i : Fin k)
/-- the multisets that occur -/
noncomputable def VV2 (h : ℕ) : Finset (Multiset ℕ) := univ.image (UU h) ∪ univ.image (VU h)
noncomputable def PP (h : ℕ) : ℕ := 2 * Fintype.card (Om h)
noncomputable def idx (h : ℕ) (S : Multiset ℕ) : ℕ := if hS : S ∈ VV2 h then ((VV2 h).equivFin ⟨S, hS⟩ : ℕ) else 0
noncomputable def mn (S : Multiset ℕ) : ℕ := sInf {a | a ∈ S}
noncomputable def mx (S : Multiset ℕ) : ℕ := S.toFinset.sup id
/-- position of the left end of `S`, and of the right end -/
noncomputable def pL (h : ℕ) (S : Multiset ℕ) : ℕ := mn S * (2 * PP h) + idx h S
noncomputable def pR (h : ℕ) (S : Multiset ℕ) : ℕ := mx S * (2 * PP h) + PP h + idx h S
/-- number of terminal pairs that is used -/
noncomputable def kk (h : ℕ) : ℕ := NN h * (2 * PP h)
variable {h k : ℕ}
lemma mem_VV2 {S : Multiset ℕ} : S ∈ VV2 h ↔ (∃ ω, UU h ω = S) ∨ ∃ ω, VU h ω = S := by unfold VV2; rw [mem_union, mem_image, mem_image]; simp
lemma VV2_facts {S : Multiset ℕ} (hS : S ∈ VV2 h) : S.card = 2^h ∧ S ≠ 0 ∧ ∀ a ∈ S, a < NN h := by
  have : S.card = 2^h ∧ ∀ a ∈ S, a < NN h := by
    rcases mem_VV2.1 hS with ⟨ω, rfl⟩ | ⟨ω, rfl⟩
    · exact ⟨(UU_facts h ω).1, (UU_facts h ω).2.2.1⟩
    · exact ⟨(UU_facts h ω).2.1, (UU_facts h ω).2.2.2.1⟩
  refine ⟨this.1, fun h0 => ?_, this.2⟩
  have h1 := this.1; rw [h0, Multiset.card_zero] at h1; have : 0 < 2^h := by positivity
  omega
lemma mn_spec {S : Multiset ℕ} (hS : S ≠ 0) : mn S ∈ S ∧ ∀ a ∈ S, mn S ≤ a :=
  ⟨Nat.sInf_mem (s := {a | a ∈ S}) (Multiset.exists_mem_of_ne_zero hS), fun a ha => Nat.sInf_le ha⟩
lemma mx_spec {S : Multiset ℕ} (hS : S ≠ 0) : mx S ∈ S ∧ ∀ a ∈ S, a ≤ mx S := by
  refine ⟨?_, fun a ha => le_sup (f := id) (Multiset.mem_toFinset.2 ha)⟩
  obtain ⟨b, hb, hb2⟩ := exists_mem_eq_sup S.toFinset (by rw [Multiset.toFinset_nonempty]; exact hS) id
  unfold mx; rw [hb2]; exact Multiset.mem_toFinset.1 hb
instance omN : ∀ h, Nonempty (Om h)
  | 0 => ⟨()⟩
  | h+1 => by
    obtain ⟨ω⟩ := omN h
    exact ⟨(fun _ => ⟨0, by unfold qq; positivity⟩, ω)⟩
lemma PP_pos : 0 < PP h := by unfold PP; have : 0 < Fintype.card (Om h) := Fintype.card_pos; omega
lemma idx_lt (S : Multiset ℕ) : idx h S < PP h := by
  unfold idx; split_ifs with hS
  · refine ((VV2 h).equivFin ⟨S, hS⟩).2.trans_le ?_
    unfold VV2 PP
    refine (card_union_le _ _).trans ?_
    have h1 := card_image_le (s := (univ : Finset (Om h))) (f := UU h)
    have h2 := card_image_le (s := (univ : Finset (Om h))) (f := VU h)
    rw [card_univ] at h1 h2; omega
  · exact PP_pos
lemma idx_inj {S T : Multiset ℕ} (hS : S ∈ VV2 h) (hT : T ∈ VV2 h) (he : idx h S = idx h T) : S = T := by
  unfold idx at he; rw [dif_pos hS, dif_pos hT] at he
  have := (VV2 h).equivFin.injective (Fin.ext he)
  exact congrArg Subtype.val this
lemma split_eq {a b c d P : ℕ} (hc : c < P) (hd : d < P) (h : a * P + c = b * P + d) : a = b ∧ c = d := by
  have hP : 0 < P := by omega
  have h1 : (a * P + c) / P = a := by rw [mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hc, add_zero]
  have h2 : (b * P + d) / P = b := by rw [mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hd, add_zero]
  have : a = b := by rw [← h1, h, h2]
  subst this; exact ⟨rfl, by omega⟩
lemma pL_inj {S T : Multiset ℕ} (hS : S ∈ VV2 h) (hT : T ∈ VV2 h) (he : pL h S = pL h T) : S = T := by
  unfold pL at he
  have := idx_lt (h := h) S; have := idx_lt (h := h) T
  exact idx_inj hS hT (split_eq (by omega) (by omega) he).2
lemma pR_inj {S T : Multiset ℕ} (hS : S ∈ VV2 h) (hT : T ∈ VV2 h) (he : pR h S = pR h T) : S = T := by
  unfold pR at he
  have := idx_lt (h := h) S; have := idx_lt (h := h) T
  have := (split_eq (P := 2 * PP h) (c := PP h + idx h S) (d := PP h + idx h T) (by omega) (by omega) (by rw [← add_assoc, ← add_assoc]; exact he)).2
  exact idx_inj hS hT (by omega)
lemma p_order {A B : Multiset ℕ} : pR h B ≤ pL h A ↔ mx B < mn A := by
  unfold pR pL
  have := idx_lt (h := h) A; have := idx_lt (h := h) B
  constructor
  · intro h1; by_contra hc
    have := Nat.mul_le_mul_right (2 * PP h) (not_lt.1 hc); omega
  · intro h1
    have := Nat.mul_le_mul_right (2 * PP h) (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this; omega
lemma p_lt {S : Multiset ℕ} (hS : S ∈ VV2 h) : pL h S < kk h ∧ pR h S < kk h := by
  obtain ⟨_, h0, h1⟩ := VV2_facts hS
  have a1 := h1 _ (mn_spec h0).1; have a2 := h1 _ (mx_spec h0).1
  have := idx_lt (h := h) S
  have b1 := Nat.mul_le_mul_right (2 * PP h) (Nat.succ_le_of_lt a1)
  have b2 := Nat.mul_le_mul_right (2 * PP h) (Nat.succ_le_of_lt a2)
  rw [Nat.succ_mul] at b1 b2
  unfold pL pR kk; omega
/-- edges between the two chains -/
noncomputable def cE (h k : ℕ) : Finset (Sym2 (VT k)) := (univ.filter fun ω : Om h => UU h ω ≠ VU h ω).image fun ω => s(VT.mid (UU h ω), VT.mid (VU h ω))
/-- edges at the terminals -/
noncomputable def sE (h k : ℕ) : Finset (Sym2 (VT k)) := ((VV2 h ×ˢ (univ : Finset (Fin k))).filter fun p => pL h p.1 = p.2).image fun p => s(VT.src p.2, VT.mid p.1)
noncomputable def tE (h k : ℕ) : Finset (Sym2 (VT k)) := ((VV2 h ×ˢ (univ : Finset (Fin k))).filter fun p => pR h p.1 = p.2).image fun p => s(VT.snk p.2, VT.mid p.1)
noncomputable def EU (h k : ℕ) : Finset (Sym2 (VT k)) := cE h k ∪ sE h k ∪ tE h k
noncomputable def cU (h k : ℕ) (e : Sym2 (VT k)) : ℝ := if e ∈ cE h k then (∑ ω : Om h, if s(VT.mid (UU h ω), VT.mid (VU h ω)) = e then (1:ℝ) else 0) / Fintype.card (Om h) else 1
noncomputable def lU (h k : ℕ) (e : Sym2 (VT k)) : ℝ := if e ∈ cE h k then 1/2^h else 0
lemma mem_cE {e : Sym2 (VT k)} : e ∈ cE h k ↔ ∃ ω, UU h ω ≠ VU h ω ∧ s(VT.mid (UU h ω), VT.mid (VU h ω)) = e := by
  unfold cE; rw [mem_image]; simp only [mem_filter, mem_univ, true_and]
lemma mem_sE {e : Sym2 (VT k)} : e ∈ sE h k ↔ ∃ S ∈ VV2 h, ∃ i : Fin k, pL h S = i ∧ s(VT.src i, VT.mid S) = e := by
  unfold sE; rw [mem_image]; constructor
  · rintro ⟨p, hp, rfl⟩; rw [mem_filter, mem_product] at hp; exact ⟨p.1, hp.1.1, p.2, hp.2, rfl⟩
  · rintro ⟨S, hS, i, hi, rfl⟩; exact ⟨(S, i), mem_filter.2 ⟨mem_product.2 ⟨hS, mem_univ _⟩, hi⟩, rfl⟩
lemma mem_tE {e : Sym2 (VT k)} : e ∈ tE h k ↔ ∃ S ∈ VV2 h, ∃ i : Fin k, pR h S = i ∧ s(VT.snk i, VT.mid S) = e := by
  unfold tE; rw [mem_image]; constructor
  · rintro ⟨p, hp, rfl⟩; rw [mem_filter, mem_product] at hp; exact ⟨p.1, hp.1.1, p.2, hp.2, rfl⟩
  · rintro ⟨S, hS, i, hi, rfl⟩; exact ⟨(S, i), mem_filter.2 ⟨mem_product.2 ⟨hS, mem_univ _⟩, hi⟩, rfl⟩
lemma src_not {i : Fin k} {x : VT k} : s(VT.src i, x) ∉ cE h k := by
  intro h1; obtain ⟨ω, _, h2⟩ := mem_cE.1 h1
  rcases Sym2.eq_iff.1 h2 with ⟨a, _⟩ | ⟨_, a⟩ <;> cases a
lemma snk_not {i : Fin k} {x : VT k} : s(VT.snk i, x) ∉ cE h k := by
  intro h1; obtain ⟨ω, _, h2⟩ := mem_cE.1 h1
  rcases Sym2.eq_iff.1 h2 with ⟨a, _⟩ | ⟨_, a⟩ <;> cases a
lemma src_edge {i : Fin k} {x : VT k} (he : s(VT.src i, x) ∈ EU h k) : ∃ S ∈ VV2 h, pL h S = i ∧ x = VT.mid S := by
  unfold EU at he; rw [mem_union, mem_union] at he
  rcases he with (he | he) | he
  · exact absurd he src_not
  · obtain ⟨S, hS, j, hj, h2⟩ := mem_sE.1 he
    rcases Sym2.eq_iff.1 h2 with ⟨a, b⟩ | ⟨a, b⟩
    · cases a; exact ⟨S, hS, hj, b.symm⟩
    · cases b
  · obtain ⟨S, hS, j, hj, h2⟩ := mem_tE.1 he
    rcases Sym2.eq_iff.1 h2 with ⟨a, b⟩ | ⟨a, b⟩
    · cases a
    · cases b
lemma snk_edge {i : Fin k} {x : VT k} (he : s(VT.snk i, x) ∈ EU h k) : ∃ S ∈ VV2 h, pR h S = i ∧ x = VT.mid S := by
  unfold EU at he; rw [mem_union, mem_union] at he
  rcases he with (he | he) | he
  · exact absurd he snk_not
  · obtain ⟨S, hS, j, hj, h2⟩ := mem_sE.1 he
    rcases Sym2.eq_iff.1 h2 with ⟨a, b⟩ | ⟨a, b⟩
    · cases a
    · cases b
  · obtain ⟨S, hS, j, hj, h2⟩ := mem_tE.1 he
    rcases Sym2.eq_iff.1 h2 with ⟨a, b⟩ | ⟨a, b⟩
    · cases a; exact ⟨S, hS, hj, b.symm⟩
    · cases b
/-- potential: number of entries below `τ` -/
noncomputable def ph (h : ℕ) (τ : ℕ) : VT k → ℕ
  | VT.mid S => S.countP (· < τ)
  | VT.src i => if hx : ∃ S ∈ VV2 h, pL h S = i then hx.choose.countP (· < τ) else 0
  | VT.snk i => if hx : ∃ S ∈ VV2 h, pR h S = i then hx.choose.countP (· < τ) else 0
lemma ph_src {τ : ℕ} {S : Multiset ℕ} (hS : S ∈ VV2 h) {i : Fin k} (hi : pL h S = i) : ph h τ (VT.src i) = S.countP (· < τ) := by
  have hx : ∃ S ∈ VV2 h, pL h S = i := ⟨S, hS, hi⟩
  simp only [ph]; rw [dif_pos hx, pL_inj hx.choose_spec.1 hS (hx.choose_spec.2.trans hi.symm)]
lemma ph_snk {τ : ℕ} {S : Multiset ℕ} (hS : S ∈ VV2 h) {i : Fin k} (hi : pR h S = i) : ph h τ (VT.snk i) = S.countP (· < τ) := by
  have hx : ∃ S ∈ VV2 h, pR h S = i := ⟨S, hS, hi⟩
  simp only [ph]; rw [dif_pos hx, pR_inj hx.choose_spec.1 hS (hx.choose_spec.2.trans hi.symm)]
lemma ph_edge (τ : ℕ) {x y : VT k} (he : s(x, y) ∈ EU h k) : (ph h τ y : ℝ) ≤ ph h τ x + 2^h * lU h k s(x, y) := by
  have p2 : (0:ℝ) < 2^h := by positivity
  by_cases hc : s(x, y) ∈ cE h k
  · have e1 : lU h k s(x, y) = 1/2^h := if_pos hc
    rw [e1, mul_one_div_cancel p2.ne']
    obtain ⟨ω, _, h2⟩ := mem_cE.1 hc
    have A := (UU_facts h ω).2.2.2.2.2 τ
    rcases Sym2.eq_iff.1 h2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [← a, ← b]; simp only [ph]; exact_mod_cast A.2
    · rw [← a, ← b]; simp only [ph]; exact_mod_cast A.1
  · have e1 : lU h k s(x, y) = 0 := if_neg hc
    rw [e1, mul_zero, add_zero]
    have he0 := he
    unfold EU at he; rw [mem_union, mem_union] at he
    rcases he with (he | he) | he
    · exact absurd he hc
    · obtain ⟨S, hS, i, hi, h2⟩ := mem_sE.1 he
      rcases Sym2.eq_iff.1 h2 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [← a, ← b, ph_src hS hi]; exact le_rfl
      · rw [← a, ← b, ph_src hS hi]; exact le_rfl
    · obtain ⟨S, hS, i, hi, h2⟩ := mem_tE.1 he
      rcases Sym2.eq_iff.1 h2 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [← a, ← b, ph_snk hS hi]; exact le_rfl
      · rw [← a, ← b, ph_snk hS hi]; exact le_rfl
lemma ph_walk (τ : ℕ) {x y : VT k} {r : ℝ} (hw : UWalk (EU h k) (lU h k) x y r) : (ph h τ y : ℝ) ≤ ph h τ x + 2^h * r := by
  induction hw with
  | nil => simp
  | step _ he ih => have := ph_edge τ he; rw [mul_add]; linarith
lemma walk_first {V : Type*} {E : Finset (Sym2 V)} {l : Sym2 V → ℝ} {u v : V} {r : ℝ} (hw : UWalk E l u v r) : u = v ∨ ∃ w, s(u, w) ∈ E := by
  induction hw with
  | nil => exact Or.inl rfl
  | @step v w r _ he ih =>
    rcases ih with rfl | ih
    · exact Or.inr ⟨w, he⟩
    · exact Or.inr ih
lemma walk_last {V : Type*} {E : Finset (Sym2 V)} {l : Sym2 V → ℝ} {u v : V} {r : ℝ} (hw : UWalk E l u v r) : u = v ∨ ∃ w, s(v, w) ∈ E := by
  cases hw with
  | nil => exact Or.inl rfl
  | @step v w r _ he => exact Or.inr ⟨v, by rw [Sym2.eq_swap]; exact he⟩
theorem feasible_U : USkewFeasible (EU h k) VT.src VT.snk (lU h k) := by
  have p2 : (0:ℝ) < 2^h := by positivity
  refine ⟨fun e _ => ?_, fun i j hij r hw => ?_⟩
  · unfold lU; split_ifs
    · positivity
    · exact le_rfl
  · rcases walk_first hw with h1 | ⟨w, h1⟩
    · cases h1
    rcases walk_last hw with h2 | ⟨w', h2⟩
    · cases h2
    obtain ⟨A, hA, hi, _⟩ := src_edge h1
    obtain ⟨B, hB, hj, _⟩ := snk_edge h2
    have ord : mx B < mn A := p_order.1 (by rw [hi, hj]; exact Fin.le_def.1 hij)
    have := ph_walk (mx B + 1) hw
    rw [ph_src hA hi, ph_snk hB hj] at this
    have a0 : A.countP (· < mx B + 1) = 0 := by
      rw [Multiset.countP_eq_zero]; intro a ha; have := (mn_spec (VV2_facts hA).2.1).2 a ha; omega
    have b0 : B.countP (· < mx B + 1) = 2^h := by
      rw [← (VV2_facts hB).1, Multiset.countP_eq_card]; intro a ha; have := (mx_spec (VV2_facts hB).2.1).2 a ha; omega
    rw [a0, b0] at this
    push_cast at this
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) p2
    linarith
lemma cU_pos {e : Sym2 (VT k)} (he : e ∈ EU h k) : 0 < cU h k e := by
  unfold cU; split_ifs with h1
  · obtain ⟨ω, _, h2⟩ := mem_cE.1 h1
    refine div_pos (sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨ω, mem_univ _, by rw [if_pos h2]; norm_num⟩) ?_
    exact_mod_cast Fintype.card_pos
  · norm_num
theorem lp_U : ∑ e ∈ EU h k, cU h k e * lU h k e ≤ 1/2^h := by
  have hM : (0:ℝ) < Fintype.card (Om h) := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ e ∈ EU h k, cU h k e * lU h k e ≤ (∑ ω : Om h, if s(VT.mid (UU h ω), VT.mid (VU h ω)) = e then (1:ℝ) else 0) * (1/(Fintype.card (Om h) * 2^h)) := by
    intro e _
    unfold cU lU; split_ifs with h
    · apply le_of_eq; field_simp
    · rw [mul_zero]; exact mul_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul, sum_comm]
  have h2 : ∑ ω : Om h, ∑ e ∈ EU h k, (if s(VT.mid (UU h ω), VT.mid (VU h ω)) = e then (1:ℝ) else 0) ≤ Fintype.card (Om h) := by
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun t _ => ?_).trans (by simp)
    rw [sum_ite_eq]; split_ifs <;> norm_num
  calc _ ≤ (Fintype.card (Om h) : ℝ) * (1/(Fintype.card (Om h) * 2^h)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 1/2^h := by field_simp
lemma UReach.symm' {V : Type*} {E : Finset (Sym2 V)} {a b : V} (h : UReach E a b) : UReach E b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head (by rw [Sym2.eq_swap]; exact h) ih
theorem cut_U (hk : kk h ≤ k) {D : Finset (Sym2 (VT k))} (hD : IsUSkewCut (EU h k) VT.src VT.snk D) : 1/2 ≤ ∑ e ∈ D, cU h k e := by
  have hnn : ∀ e ∈ D, 0 ≤ cU h k e := fun e he => (cU_pos (hD.1 he)).le
  by_cases hF : ∃ e ∈ D, e ∉ cE h k
  · obtain ⟨e, he, he2⟩ := hF
    have h1 : cU h k e = 1 := if_neg he2
    have := single_le_sum hnn he
    rw [h1] at this; linarith
  push Not at hF
  have hM : (0:ℝ) < Fintype.card (Om h) := by exact_mod_cast Fintype.card_pos
  -- intervals in one component meet
  have meet : ∀ A ∈ VV2 h, ∀ B ∈ VV2 h, UReach (EU h k \ D) (VT.mid A) (VT.mid B) → mn A ≤ mx B := by
    intro A hA B hB hr
    by_contra hc
    have o := (p_order (h := h) (A := A) (B := B)).2 (not_le.1 hc)
    have l1 := (p_lt hA).1.trans_le hk; have l2 := (p_lt hB).2.trans_le hk
    have e1 : s(VT.src ⟨pL h A, l1⟩, VT.mid A) ∈ EU h k \ D := by
      rw [mem_sdiff]
      exact ⟨by unfold EU; exact mem_union_left _ (mem_union_right _ (mem_sE.2 ⟨A, hA, _, rfl, rfl⟩)), fun h1 => src_not (hF _ h1)⟩
    have e2 : s(VT.mid B, VT.snk ⟨pR h B, l2⟩) ∈ EU h k \ D := by
      rw [Sym2.eq_swap, mem_sdiff]
      exact ⟨by unfold EU; exact mem_union_right _ (mem_tE.2 ⟨B, hB, _, rfl, rfl⟩), fun h1 => snk_not (hF _ h1)⟩
    exact hD.2 ⟨pL h A, l1⟩ ⟨pR h B, l2⟩ (Fin.le_def.2 o) (Relation.ReflTransGen.tail (Relation.ReflTransGen.head e1 hr) e2)
  -- the largest left end in the component
  obtain ⟨F, hFd⟩ : ∃ F : Multiset ℕ → ℕ, F = fun S => if S ∈ VV2 h then ((VV2 h).filter fun A => UReach (EU h k \ D) (VT.mid S) (VT.mid A)).sup mn else mn S := ⟨_, rfl⟩
  have sel : ∀ S, S ≠ 0 → Btw S (F S) := by
    intro S h0
    refine ⟨mn S, (mn_spec h0).1, mx S, (mx_spec h0).1, ?_, ?_⟩
    · rw [hFd]; dsimp only; split_ifs with hS
      · exact le_sup (f := mn) (mem_filter.2 ⟨hS, Relation.ReflTransGen.refl⟩)
      · exact le_rfl
    · rw [hFd]; dsimp only; split_ifs with hS
      · refine Finset.sup_le fun A hA => ?_
        rw [mem_filter] at hA
        exact meet A hA.1 S hS hA.2.symm'
      · exact (mx_spec h0).2 _ (mn_spec h0).1
  have ag := agree h F sel
  have rl := rr_lt h
  have rl2 : rr h ≤ 1/2 := by have : (0:ℝ) < 2/2^(h+2) := by positivity
                              linarith
  -- a disagreement uses a deleted edge
  have pt : ∀ ω : Om h, 1 ≤ (if F (UU h ω) = F (VU h ω) then (1:ℝ) else 0) + if s(VT.mid (UU h ω), VT.mid (VU h ω)) ∈ D then (1:ℝ) else 0 := by
    intro ω
    by_cases h1 : F (UU h ω) = F (VU h ω)
    · rw [if_pos h1]; split_ifs <;> norm_num
    by_cases h2 : s(VT.mid (UU h ω), VT.mid (VU h ω)) ∈ D
    · rw [if_pos h2]; split_ifs <;> norm_num
    exfalso; apply h1
    have hU : UU h ω ∈ VV2 h := mem_VV2.2 (Or.inl ⟨ω, rfl⟩)
    have hV : VU h ω ∈ VV2 h := mem_VV2.2 (Or.inr ⟨ω, rfl⟩)
    have ne : UU h ω ≠ VU h ω := fun h3 => h1 (by rw [h3])
    have ed : UReach (EU h k \ D) (VT.mid (UU h ω)) (VT.mid (VU h ω)) := by
      refine Relation.ReflTransGen.single (mem_sdiff.2 ⟨?_, h2⟩)
      unfold EU; exact mem_union_left _ (mem_union_left _ (mem_cE.2 ⟨ω, ne, rfl⟩))
    rw [hFd]; dsimp only; rw [if_pos hU, if_pos hV]
    congr 1
    refine filter_congr fun A _ => ⟨fun h3 => ed.symm'.trans h3, fun h3 => ed.trans h3⟩
  have tot := sum_le_sum fun (ω : Om h) (_ : ω ∈ univ) => pt ω
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_add_distrib] at tot
  have h3 : (∑ ω : Om h, if s(VT.mid (UU h ω), VT.mid (VU h ω)) ∈ D then (1:ℝ) else 0) / Fintype.card (Om h) ≤ ∑ e ∈ D, cU h k e := by
    have : ∀ e ∈ D, (∑ ω : Om h, if s(VT.mid (UU h ω), VT.mid (VU h ω)) = e then (1:ℝ) else 0) / Fintype.card (Om h) ≤ cU h k e := by
      intro e he; unfold cU; rw [if_pos (hF e he)]
    refine le_trans (le_of_eq ?_) (sum_le_sum this)
    rw [← sum_div, sum_comm]
    simp only [sum_ite_eq]
  refine le_trans ?_ h3
  rw [div_le_div_iff₀ (by norm_num) hM]
  have := mul_le_mul_of_nonneg_right rl2 hM.le
  linarith
/-! ### Size -/
lemma NN_ge (h : ℕ) : h + 2 ≤ NN h := by
  induction h with
  | zero => simp [NN]
  | succ h ih =>
    simp only [NN]
    have h1 : NN h < 2^(NN h) := Nat.lt_two_pow_self
    have h2 : 2^(NN h) ≤ (qq h + 2)^(NN h) := Nat.pow_le_pow_left (by omega) _
    omega
lemma size (h : ℕ) : (kk h)^2 ≤ TT (h+4) := by
  induction h with
  | zero =>
    have : Fintype.card (Om 0) = 1 := Fintype.card_unit
    unfold kk PP; rw [this]; norm_num [NN, TT]
  | succ h ih =>
    have cardE : Fintype.card (Om (h+1)) = (qq h)^(NN h) * Fintype.card (Om h) := by
      have : Fintype.card (Om (h+1)) = Fintype.card (Fin (NN h) → Fin (qq h)) * Fintype.card (Om h) := Fintype.card_prod _ _
      rw [this, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    obtain ⟨O, hO⟩ : ∃ O, O = Fintype.card (Om h) := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, N = NN h := ⟨_, rfl⟩
    have O1 : 1 ≤ O := by rw [hO]; exact Fintype.card_pos
    have N2 : h + 2 ≤ N := by rw [hN]; exact NN_ge h
    have e1 : kk (h+1) = 4 * ((qq h + 2)^N * ((qq h)^N * O)) := by unfold kk PP; rw [cardE, ← hO]; simp only [NN]; rw [← hN]; ring
    have e2 : kk h = 4 * (N * O) := by unfold kk PP; rw [← hO, ← hN]; ring
    have b1 : (qq h + 2)^N ≤ 2^((h+4)*N) := by
      rw [pow_mul]; refine Nat.pow_le_pow_left ?_ N
      unfold qq; have : 2^(h+4) = 2 * 2^(h+3) := by ring
      have : 2 ≤ 2^(h+3) := by calc 2 = 2^1 := by norm_num
                                _ ≤ 2^(h+3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have b2 : (qq h)^N = 2^((h+3)*N) := by unfold qq; rw [← pow_mul]
    have b3 : O ≤ 2^O := Nat.lt_two_pow_self.le
    have b4 : kk (h+1) ≤ 2^(2 + ((h+4)*N + ((h+3)*N + O))) := by
      rw [e1, b2, pow_add, pow_add, pow_add]
      exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul b1 (Nat.mul_le_mul le_rfl b3))
    show (kk (h+1))^2 ≤ 2^(TT (h+4))
    refine (Nat.pow_le_pow_left b4 2).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) (le_trans ?_ ih)
    rw [e2]
    have c1 : N ≤ N * O := Nat.le_mul_of_pos_right _ O1
    have c2 : O ≤ N * O := Nat.le_mul_of_pos_left _ (by omega)
    have c4 : (2*h+7)*N ≤ (2*N+3)*(N*O) := Nat.mul_le_mul (by omega) c1
    have c6 : 2 ≤ N * O := by omega
    have g : (2 + ((h+4)*N + ((h+3)*N + O))) * 2 = 4 + 2*((2*h+7)*N) + 2*O := by ring
    rw [g]
    have c7 : (2*N+3)*(N*O) ≤ (2*(N*O)+3)*(N*O) := Nat.mul_le_mul_right _ (by omega)
    have c8 := c4.trans c7
    generalize N * O = Z at *
    generalize (2*h+7)*N = Y at *
    have e3 : (4*Z)^2 = 16*(Z*Z) := by ring
    have e4 : (2*Z+3)*Z = 2*(Z*Z) + 3*Z := by ring
    have e5 : 2*Z ≤ Z*Z := Nat.mul_le_mul_right _ c6
    rw [e3]; rw [e4] at c8; omega
lemma kk_le (h : ℕ) : kk h ≤ TT (h+4) := le_trans (Nat.le_self_pow (by norm_num) _) (size h)
/-- **Lower bound for undirected skew multicut.** -/
theorem uskew_lower {k : ℕ} (hk : TT 4 < k) : ∃ (V : Type) (E : Finset (Sym2 V)) (s t : Fin k → V) (c l : Sym2 V → ℝ),
    Function.Injective (Sum.elim s t) ∧ (∀ e ∈ E, 0 < c e) ∧ USkewFeasible E s t l ∧
      ∀ D, IsUSkewCut E s t D → 0 < ∑ e ∈ D, c e ∧ 2^(lst k) / 64 * ∑ e ∈ E, c e * l e ≤ ∑ e ∈ D, c e := by
  have h5 : 5 ≤ lst k := by
    by_contra hc
    have : TT (lst k) ≤ TT 4 := monotone_nat_of_le_succ (fun n => (lt_TT' n)) (by omega)
    have := le_TT_lst k; omega
  obtain ⟨h, hh⟩ : ∃ h, lst k = h + 5 := ⟨lst k - 5, by omega⟩
  have hk2 : kk h ≤ k := by
    refine (kk_le h).trans ?_
    by_contra hc
    exact Nat.find_min (⟨k, (lt_TT k).le⟩ : ∃ h, k ≤ TT h) (show h+4 < lst k by omega) (not_le.1 hc).le
  refine ⟨VT k, EU h k, VT.src, VT.snk, cU h k, lU h k, ?_, fun e he => cU_pos he, feasible_U, fun D hD => ?_⟩
  · rintro (a | a) (b | b) h1 <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1 <;> cases h1 <;> rfl
  · have h1 := cut_U hk2 hD
    refine ⟨by linarith, ?_⟩
    calc (2:ℝ)^(lst k) / 64 * ∑ e ∈ EU h k, cU h k e * lU h k e ≤ 2^(lst k) / 64 * (1/2^h) := mul_le_mul_of_nonneg_left lp_U (by positivity)
      _ = 1/2 := by rw [hh, pow_add]; field_simp; norm_num
      _ ≤ _ := h1
end OrderedCuts
