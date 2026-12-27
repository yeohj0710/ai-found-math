import CyclicFeedback.Skew
import CyclicFeedback.Digraph

/-! Upper bound on the girth by path exchange (section 3). -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
/-! ### Upper bound -/
section upper
variable {V : Type*} [Fintype V] {G : V → V → Prop}
/-- vertices of the split graph -/
inductive SV (V : Type*) (h : ℕ) : Type _
  | inp (v : V)
  | out (v : V)
  | src (i : Fin h)
  | snk (i : Fin h)
lemma Step.append {v w x : V} {r q : ℕ} (h1 : Step G v w r) (h2 : Step G w x q) : Step G v x (r+q) := by
  induction h2 with
  | nil => exact h1
  | step _ h ih => exact ih.step h
lemma step_path {p : ℕ → V} (hp : ∀ i, G (p i) (p (i+1))) (a k : ℕ) : Step G (p a) (p (a+k)) k := by
  induction k with
  | zero => exact Step.nil
  | succ k ih => exact ih.step (hp _)
/-- arcs of the split graph: the arc `inp v → out v` for `v ∈ A`, and the old arcs -/
def SA (G : V → V → Prop) (A : Finset V) {h : ℕ} (p : Fin h → V) : SV V h → SV V h → Prop
  | SV.inp v, SV.out w => v = w ∧ v ∈ A
  | SV.out v, SV.inp w => v ∈ A ∧ w ∈ A ∧ G v w
  | SV.src i, SV.inp w => w ∈ A ∧ G (p i) w
  | SV.out v, SV.snk j => v ∈ A ∧ G v (p j)
  | SV.src i, SV.snk j => G (p i) (p j)
  | _, _ => False
instance (h : ℕ) : Fintype (SV V h) := Fintype.ofEquiv (V ⊕ V ⊕ Fin h ⊕ Fin h)
  { toFun := fun x => match x with | .inl v => .inp v | .inr (.inl v) => .out v | .inr (.inr (.inl i)) => .src i | .inr (.inr (.inr i)) => .snk i
    invFun := fun x => match x with | .inp v => .inl v | .out v => .inr (.inl v) | .src i => .inr (.inr (.inl i)) | .snk i => .inr (.inr (.inr i))
    left_inv := by rintro (v | v | v | v) <;> rfl
    right_inv := by rintro (v | v | v | v) <;> rfl }
/-- length of an arc of the split graph -/
def isSplit {h : ℕ} : SV V h × SV V h → Prop
  | (SV.inp _, SV.out _) => True
  | _ => False
theorem path_exchange {g h : ℕ} (hg : GirthGe G g) (h1 : 1 ≤ h) (h2 : h < g) {S : Finset V} (hS : MinFVS G S) (p : ℕ → V) (hpS : ∀ i, p i ∈ S) (hp : ∀ i, G (p i) (p (i+1))) :
    (h:ℝ) * ((g:ℝ) - h) ≤ 32 * Real.log (Nat.log 2 (h+1) + 2) * Fintype.card V := by
  -- the path vertices are distinct
  have inj : ∀ i j, i < h → j < h → p i = p j → i = j := by
    have key : ∀ i j, i < j → j < h → p i ≠ p j := by
      intro i j hij hj he
      have := step_path hp i (j-i)
      rw [show i+(j-i) = j by omega, ← he] at this
      have := hg _ _ this (by omega); omega
    intro i j hi hj he
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he (key i j h hj)
    · exact h
    · exact absurd he.symm (key j i h hi)
  obtain ⟨A, hA⟩ : ∃ A : Finset V, A = Sᶜ := ⟨_, rfl⟩
  have mA : ∀ v, v ∈ A ↔ v ∉ S := by intro v; rw [hA, mem_compl]
  obtain ⟨P, hP⟩ : ∃ P : Fin h → V, P = fun i : Fin h => p i.val := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset (SV V h × SV V h), E = univ.filter fun e => SA G A P e.1 e.2 := ⟨_, rfl⟩
  have mE : ∀ a b, (a, b) ∈ E ↔ SA G A P a b := by intro a b; rw [hE, mem_filter]; simp
  have gh : (0:ℝ) < (g:ℝ) - h := by have : (h:ℝ) < g := by exact_mod_cast h2
                                    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 32 * Real.log (Nat.log 2 (h+1) + 2) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by have : (0:ℝ) ≤ Nat.log 2 (h+1) := Nat.cast_nonneg _; linarith))
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = K * (Fintype.card V / ((g:ℝ) - h)) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; exact mul_nonneg K0 (div_nonneg (Nat.cast_nonneg _) gh.le)
  obtain ⟨c, hc⟩ : ∃ c : SV V h × SV V h → ℝ, c = fun e => if isSplit e then 1 else Q + 1 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : SV V h × SV V h → ℝ, l = fun e => if isSplit e then 1/((g:ℝ) - h) else 0 := ⟨_, rfl⟩
  have c0 : ∀ e, 0 ≤ c e := by intro e; rw [hc]; dsimp only; split_ifs <;> linarith
  -- walks from a source
  have inv : ∀ (i : Fin h) (x : SV V h) (r : ℝ), Walk E l (SV.src i) x r → ∃ k : ℕ, r = k * (1/((g:ℝ) - h)) ∧
      match x with
      | SV.inp w => Step G (p i) w (k+1)
      | SV.out w => Step G (p i) w k
      | SV.src j => j = i ∧ k = 0
      | SV.snk j => Step G (p i) (p j) (k+1) := by
    intro i x r hw
    induction hw with
    | nil => exact ⟨0, by simp, rfl, rfl⟩
    | @step v w r _ he ih =>
      obtain ⟨k, hk, ih⟩ := ih
      rw [mE] at he
      rcases v with v | v | v | v <;> rcases w with w | w | w | w <;> simp only [SA] at he
      · obtain ⟨rfl, _⟩ := he
        refine ⟨k+1, ?_, ih⟩
        rw [hk, hl]; simp only [isSplit, if_true]; push_cast; ring
      · exact ⟨k, by rw [hk, hl]; simp [isSplit], ih.step he.2.2⟩
      · exact ⟨k, by rw [hk, hl]; simp [isSplit], by rw [hP] at he; exact ih.step he.2⟩
      · obtain ⟨rfl, rfl⟩ := ih
        exact ⟨0, by rw [hk, hl]; simp [isSplit], by rw [hP] at he; exact Step.nil.step he.2⟩
      · obtain ⟨rfl, rfl⟩ := ih
        exact ⟨0, by rw [hk, hl]; simp [isSplit], by rw [hP] at he; exact Step.nil.step he⟩
  have feas : SkewFeasible E SV.src SV.snk l := by
    refine ⟨fun e _ => by rw [hl]; dsimp only; split_ifs; · positivity
                          · exact le_rfl, fun i j hij r hw => ?_⟩
    obtain ⟨k, hk, st⟩ := inv i _ r hw
    simp only at st
    have hij' := Fin.le_def.1 hij
    have cl := st.append (step_path hp j (i-j))
    rw [show (j:ℕ) + (i-j) = i by omega] at cl
    have hh := hg _ _ cl (by omega)
    have hi := i.2
    rw [hk, mul_one_div, le_div_iff₀ gh]
    have : (g:ℝ) ≤ k + h := by exact_mod_cast (show g ≤ k + h by omega)
    linarith
  obtain ⟨D, ⟨hD1, hD2⟩, hD3⟩ := skew_upper E SV.src SV.snk c l (fun e _ => c0 e) feas
  -- total length
  have tot : ∑ e ∈ E, c e * l e ≤ Fintype.card V / ((g:ℝ) - h) := by
    have h3 : ∑ e ∈ E, c e * l e ≤ ∑ e ∈ (univ : Finset V).image (fun v => ((SV.inp v, SV.out v) : SV V h × SV V h)), 1/((g:ℝ) - h) := by
      have h4 : ∑ e ∈ E, c e * l e = ∑ e ∈ E.filter isSplit, 1/((g:ℝ) - h) := by
        rw [sum_filter]; refine sum_congr rfl fun e _ => ?_
        rw [hc, hl]; dsimp only; split_ifs <;> simp
      rw [h4]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      rintro ⟨a, b⟩ he
      rw [mem_filter, mE] at he
      rcases a with a | a | a | a <;> rcases b with b | b | b | b <;> simp only [SA, isSplit, and_false] at he
      rw [mem_image]; exact ⟨a, mem_univ _, by rw [he.1.1]⟩
    refine h3.trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ gh.le
    exact_mod_cast card_image_le.trans (le_of_eq card_univ)
  have cD : ∑ e ∈ D, c e ≤ Q := by rw [hQ]; rw [← hK] at hD3; exact hD3.trans (mul_le_mul_of_nonneg_left tot K0)
  have split : ∀ e ∈ D, isSplit e := by
    intro e he; by_contra hn
    have h3 : c e ≤ _ := single_le_sum (fun e _ => c0 e) he
    have h4 : c e = Q + 1 := by rw [hc]; exact if_neg hn
    linarith
  obtain ⟨X, hX⟩ : ∃ X : Finset V, X = univ.filter fun v => ((SV.inp v, SV.out v) : SV V h × SV V h) ∈ D := ⟨_, rfl⟩
  have mX : ∀ v, v ∈ X ↔ ((SV.inp v, SV.out v) : SV V h × SV V h) ∈ D := by intro v; rw [hX, mem_filter]; simp
  have cX : (X.card : ℝ) ≤ Q := by
    refine le_trans ?_ cD
    have h3 : (X.card : ℝ) = ∑ e ∈ X.image (fun v => ((SV.inp v, SV.out v) : SV V h × SV V h)), c e := by
      rw [sum_image (by intro a _ b _ hab; simpa using hab)]
      rw [hc]; simp [isSplit]
    rw [h3]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => c0 e
    intro e he; rw [mem_image] at he; obtain ⟨v, hv, rfl⟩ := he; exact (mX v).1 hv
  obtain ⟨T, hT⟩ : ∃ T : Finset V, T = (range h).image p := ⟨_, rfl⟩
  have mT : ∀ v, v ∈ T ↔ ∃ i : Fin h, v = p i := by
    intro v; rw [hT, mem_image]; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, mem_range.1 hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, mem_range.2 i.2, rfl⟩
  have cT : T.card = h := by
    rw [hT, card_image_of_injOn, card_range]
    intro i hi j hj hij; exact inj i j (mem_range.1 hi) (mem_range.1 hj) hij
  have TS : T ⊆ S := by intro v hv; obtain ⟨i, rfl⟩ := (mT v).1 hv; exact hpS i
  obtain ⟨R, hR⟩ : ∃ R, R = On G ((S \ T) ∪ X)ᶜ := ⟨_, rfl⟩
  have mR : ∀ v w, R v w → (v ∉ X ∧ (v ∈ A ∨ v ∈ T)) ∧ (w ∉ X ∧ (w ∈ A ∨ w ∈ T)) ∧ G v w := by
    intro v w h3; rw [hR] at h3; unfold On at h3
    have cv : ∀ v, v ∈ ((S \ T) ∪ X)ᶜ → v ∉ X ∧ (v ∈ A ∨ v ∈ T) := by
      intro v hv; rw [mem_compl, mem_union, mem_sdiff, not_or, not_and, not_not] at hv
      refine ⟨hv.2, ?_⟩
      by_cases h4 : v ∈ S
      · exact Or.inr (hv.1 h4)
      · exact Or.inl ((mA v).2 h4)
    exact ⟨cv v h3.1, cv w h3.2.1, h3.2.2⟩
  have ED : ∀ a b, SA G A P a b → ¬ isSplit (a, b) → (a, b) ∈ E \ D := fun a b h3 h4 => mem_sdiff.2 ⟨(mE a b).2 h3, fun h5 => h4 (split _ h5)⟩
  have key : ∀ (i : Fin h) w, Relation.TransGen R (p i) w → (w ∈ A ∧ w ∉ X ∧ ∃ i' : Fin h, i ≤ i' ∧ Reach (E \ D) (SV.src i') (SV.inp w)) ∨ ∃ j : Fin h, w = p j ∧ i < j := by
    -- one step from a path vertex
    have one : ∀ (j : Fin h) w, R (p j) w → (w ∈ A ∧ w ∉ X ∧ ∃ i' : Fin h, j ≤ i' ∧ Reach (E \ D) (SV.src i') (SV.inp w)) ∨ ∃ j' : Fin h, w = p j' ∧ j < j' := by
      intro j w h3
      obtain ⟨_, ⟨wx, hw⟩, hG⟩ := mR _ _ h3
      rcases hw with hw | hw
      · exact Or.inl ⟨hw, wx, j, le_rfl, Relation.ReflTransGen.single (ED _ _ (by rw [hP]; exact ⟨hw, hG⟩) (by simp [isSplit]))⟩
      · obtain ⟨j', rfl⟩ := (mT w).1 hw
        refine Or.inr ⟨j', rfl, ?_⟩
        by_contra hc
        exact hD2 j j' (not_lt.1 hc) (Relation.ReflTransGen.single (ED _ _ (by rw [hP]; exact hG) (by simp [isSplit])))
    intro i w h3
    induction h3 with
    | single h3 => exact one i _ h3
    | @tail v w _ h3 ih =>
      rcases ih with ⟨vA, vX, i', hi', hr⟩ | ⟨j, rfl, hj⟩
      · obtain ⟨_, ⟨wx, hw⟩, hG⟩ := mR _ _ h3
        have hr2 : Reach (E \ D) (SV.src i') (SV.out v) := by
          refine Relation.ReflTransGen.tail hr (mem_sdiff.2 ⟨(mE _ _).2 ⟨rfl, vA⟩, fun h5 => vX ((mX v).2 h5)⟩)
        rcases hw with hw | hw
        · exact Or.inl ⟨hw, wx, i', hi', Relation.ReflTransGen.tail hr2 (ED _ _ ⟨vA, hw, hG⟩ (by simp [isSplit]))⟩
        · obtain ⟨j', rfl⟩ := (mT w).1 hw
          refine Or.inr ⟨j', rfl, ?_⟩
          by_contra hc
          exact hD2 i' j' ((not_lt.1 hc).trans hi') (Relation.ReflTransGen.tail hr2 (ED _ _ (by rw [hP]; exact ⟨vA, hG⟩) (by simp [isSplit])))
      · rcases one j w h3 with ⟨a1, a2, i', a3, a4⟩ | ⟨j', a1, a2⟩
        · exact Or.inl ⟨a1, a2, i', hj.le.trans a3, a4⟩
        · exact Or.inr ⟨j', a1, hj.trans a2⟩
  have noT : ∀ i : Fin h, ¬ Relation.TransGen R (p i) (p i) := by
    intro i h3
    rcases key i _ h3 with ⟨a1, _⟩ | ⟨j, a1, a2⟩
    · exact (mA _).1 a1 (hpS i)
    · exact a2.ne (Fin.ext (inj i j i.2 j.2 a1))
  have fvs : FVS G ((S \ T) ∪ X) := by
    intro v hv
    rw [← hR] at hv
    -- either the walk stays in `A` or it meets the path
    have dich : ∀ w, Relation.TransGen R v w → Relation.TransGen (On G Sᶜ) v w ∨ ∃ i : Fin h, Relation.ReflTransGen R v (p i) ∧ Relation.ReflTransGen R (p i) w := by
      intro w h3
      induction h3 with
      | @single w h3 =>
        obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, hG⟩ := mR _ _ h3
        rcases a1 with a1 | a1
        · rcases a2 with a2 | a2
          · rw [hA] at a1 a2; exact Or.inl (Relation.TransGen.single ⟨a1, a2, hG⟩)
          · obtain ⟨i, rfl⟩ := (mT _).1 a2; exact Or.inr ⟨i, Relation.ReflTransGen.single h3, Relation.ReflTransGen.refl⟩
        · obtain ⟨i, rfl⟩ := (mT _).1 a1; exact Or.inr ⟨i, Relation.ReflTransGen.refl, Relation.ReflTransGen.single h3⟩
      | @tail u w h4 h3 ih =>
        rcases ih with ih | ⟨i, a1, a2⟩
        · obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, hG⟩ := mR _ _ h3
          rcases a1 with a1 | a1
          · rcases a2 with a2 | a2
            · rw [hA] at a1 a2; exact Or.inl (ih.tail ⟨a1, a2, hG⟩)
            · obtain ⟨i, rfl⟩ := (mT _).1 a2; exact Or.inr ⟨i, (h4.tail h3).to_reflTransGen, Relation.ReflTransGen.refl⟩
          · obtain ⟨i, rfl⟩ := (mT _).1 a1; exact Or.inr ⟨i, h4.to_reflTransGen, Relation.ReflTransGen.single h3⟩
        · exact Or.inr ⟨i, a1, a2.tail h3⟩
    rcases dich v hv with h3 | ⟨i, a1, a2⟩
    · exact hS.1 v h3
    · exact noT i (Relation.TransGen.trans_right a2 (Relation.TransGen.trans_left hv a1))
  have fin := hS.2 _ fvs
  have c1 := card_union_le (S \ T) X
  have c2 := card_sdiff_add_card_eq_card TS
  have hX2 : h ≤ X.card := by omega
  have : (h:ℝ) ≤ Q := le_trans (by exact_mod_cast hX2) cX
  rw [hQ, mul_div_assoc', le_div_iff₀ gh] at this
  rw [← hK]; exact this
/-- a cycle inside `S` gives an endless walk inside `S` -/
lemma endless {S : Finset V} (hc : ¬ Acyc G S) : ∃ p : ℕ → V, (∀ i, p i ∈ S) ∧ ∀ i, G (p i) (p (i+1)) := by
  unfold Acyc at hc; push Not at hc
  obtain ⟨v, hv⟩ := hc
  have next : ∀ w : {w // w ∈ S ∧ Relation.ReflTransGen (On G S) w v}, ∃ u : {w // w ∈ S ∧ Relation.ReflTransGen (On G S) w v}, G w u := by
    have hv1 : ∃ u, On G S v u ∧ Relation.ReflTransGen (On G S) u v := Relation.TransGen.head'_iff.1 hv
    rintro ⟨w, hw, hw2⟩
    rcases Relation.ReflTransGen.cases_head hw2 with rfl | ⟨u, h1, h2⟩
    · obtain ⟨u, h1, h2⟩ := hv1; exact ⟨⟨u, h1.2.1, h2⟩, h1.2.2⟩
    · exact ⟨⟨u, h1.2.1, h2⟩, h1.2.2⟩
  choose f hf using next
  have hvS : v ∈ S := by obtain ⟨u, h1, _⟩ := Relation.TransGen.head'_iff.1 hv; exact h1.1
  refine ⟨fun i => (f^[i] ⟨v, hvS, Relation.ReflTransGen.refl⟩).1, fun i => (f^[i] _).2.1, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']; exact hf _
/-- the girth is at most the number of vertices once there is a cycle -/
lemma girth_le_card {g : ℕ} (hg : GirthGe G g) {S : Finset V} (hc : ¬ Acyc G S) : g ≤ Fintype.card V := by
  obtain ⟨p, hpS, hp⟩ := endless hc
  have : ((range g).image p).card = g := by
    rw [card_image_of_injOn, card_range]
    have key : ∀ i j, i < j → j < g → p i ≠ p j := by
      intro i j hij hj he
      have := step_path hp i (j-i)
      rw [show i+(j-i) = j by omega, ← he] at this
      have := hg _ _ this (by omega); omega
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he (key i j h (mem_range.1 hj))
    · exact h
    · exact absurd he.symm (key j i h (mem_range.1 hi))
  rw [← this]; exact card_le_univ _
/-- **Upper bound.** If a least feedback vertex set contains a cycle, the girth is at most of order `√(n log log n)`. -/
theorem girth_upper {g : ℕ} (hg : GirthGe G g) {S : Finset V} (hS : MinFVS G S) (hc : ¬ Acyc G S) :
    (g:ℝ)^2 ≤ 200 * Real.log (Nat.log 2 (Fintype.card V + 1) + 2) * Fintype.card V := by
  obtain ⟨p, hpS, hp⟩ := endless hc
  have gn := girth_le_card hg hc
  have n1 : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨p 0⟩
  have L1 : 1 ≤ Real.log (Nat.log 2 (Fintype.card V + 1) + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h0 : 1 ≤ Fintype.card V := by exact_mod_cast n1
    have h1 : 1 ≤ Nat.log 2 (Fintype.card V + 1) := Nat.log_pos (by norm_num) (by omega)
    have : (1:ℝ) ≤ Nat.log 2 (Fintype.card V + 1) := by exact_mod_cast h1
    have := Real.exp_one_lt_d9; linarith
  have big : 1 ≤ Real.log (Nat.log 2 (Fintype.card V + 1) + 2) * Fintype.card V := one_le_mul_of_one_le_of_one_le L1 n1
  by_cases g2 : g < 2
  · have : (g:ℝ) ≤ 1 := by exact_mod_cast (by omega : g ≤ 1)
    have : (g:ℝ)^2 ≤ 1 := by have : (0:ℝ) ≤ g := Nat.cast_nonneg _
                             nlinarith
    linarith
  obtain ⟨h, hh⟩ : ∃ h, h = g/2 := ⟨_, rfl⟩
  have m := path_exchange hg (h := h) (by omega) (by omega) hS p hpS hp
  have m2 : Real.log (Nat.log 2 (h+1) + 2) ≤ Real.log (Nat.log 2 (Fintype.card V + 1) + 2) := by
    refine Real.log_le_log (by positivity) ?_
    have : Nat.log 2 (h+1) ≤ Nat.log 2 (Fintype.card V + 1) := Nat.log_mono_right (by omega)
    have : (Nat.log 2 (h+1) : ℝ) ≤ Nat.log 2 (Fintype.card V + 1) := by exact_mod_cast this
    linarith
  have m3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m2 (show (0:ℝ) ≤ 32 by norm_num)) (show (0:ℝ) ≤ Fintype.card V by linarith)
  have q1 : 2 * (h:ℝ) ≤ g := by exact_mod_cast (by omega : 2 * h ≤ g)
  have q2 : (g:ℝ) ≤ 2 * h + 1 := by exact_mod_cast (by omega : g ≤ 2 * h + 1)
  have q3 : (g:ℝ)^2 ≤ 4 * (h * (g - h)) + 1 := by nlinarith
  linarith
end upper
end CyclicFeedback
