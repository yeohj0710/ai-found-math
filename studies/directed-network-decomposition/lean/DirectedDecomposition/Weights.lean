import DirectedDecomposition.Pairs

/-! The single cost that controls all counts at once (section 6). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]

def ee (es : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => es j

/-- numerical conditions for the pair counts of one other colour -/
structure NumP (k : ℕ) (Xc A : ℝ) (sz sz' ki es : ℕ → ℝ) (q q' bp : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ i j, 0 < bp i j
  p1 : ∀ i j, A * q i j ≤ bp i (j+1) / Xc
  p1' : ∀ i j, A * q i j ≤ bp (i+1) j / Xc
  p2 : ∀ i j, i + 1 < k → j + 1 < k → A * (if j ≤ i then ki j * sz i else ki i * sz j) + A^2 * (2 * q i j) ≤ bp (i+1) (j+1) / Xc
  p3 : ∀ i j, q i j + 3 * bp i j + ee es i * sz' j + sz' i * ee es j ≤ q' i j

/-- index of the counted sets -/
abbrev Ix (c : ι) := {B : Finset ι // c ∉ B ∧ B ≠ {c}ᶜ}
/-- index of the pair constraints -/
abbrev Qx (c : ι) := {q : ι × Finset ι × Finset ι // q.1 ≠ c ∧ q.1 ∉ q.2.1 ∧ q.1 ∉ q.2.2}

lemma card_Ix (c : ι) : Fintype.card (Ix c) ≤ 2^(Fintype.card ι) := by
  refine (Fintype.card_subtype_le _).trans ?_; rw [Fintype.card_finset]

lemma card_Qx (c : ι) : Fintype.card (Qx c) ≤ Fintype.card ι * (2^(Fintype.card ι) * 2^(Fintype.card ι)) := by
  refine (Fintype.card_subtype_le _).trans ?_; rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_finset]

section weights
variable (F : ι → Finset V) (β : ι → V → Finset V) (c : ι) (ki : ℕ → ℝ) (bs : ℕ → ℝ) (bp : ι → ℕ → ℕ → ℝ)

noncomputable def Yc (B : Finset ι) : Finset V := FB F (B.erase c)

abbrev Xi := Ix c ⊕ (Qx c ⊕ (Qx c ⊕ Qx c))

noncomputable def wu : Xi c → V → ℝ
  | .inl i, y => if y ∈ FB F i.1 then 1 else 0
  | .inr (.inl q), y => if c ∈ q.1.2.2 then (if y ∈ Yc F c q.1.2.2 then ∑ z ∈ FB F q.1.2.1, (if y ∈ β q.1.1 z then (1:ℝ) else 0) else 0) else 0
  | .inr (.inr (.inl q)), z => if c ∈ q.1.2.1 then (if z ∈ Yc F c q.1.2.1 then ((FB F q.1.2.2 ∩ β q.1.1 z).card : ℝ) else 0) else 0
  | .inr (.inr (.inr _)), _ => 0

noncomputable def wp : Xi c → V → V → ℝ
  | .inr (.inr (.inr q)), z, y => if c ∈ q.1.2.1 ∧ c ∈ q.1.2.2 then
      (if z ∈ Yc F c q.1.2.1 then (if y ∈ Yc F c q.1.2.2 then (if y ∈ β q.1.1 z then 1 else 0) else 0) else 0) else 0
  | _, _, _ => 0

noncomputable def wk : Xi c → V → ℝ
  | .inr (.inr (.inr q)), y => if c ∈ q.1.2.1 ∧ c ∈ q.1.2.2 then
      (if q.1.2.2.card - 1 ≤ q.1.2.1.card - 1 then (if y ∈ Yc F c q.1.2.1 then ki (q.1.2.2.card - 1) else 0)
        else (if y ∈ Yc F c q.1.2.2 then ki (q.1.2.1.card - 1) else 0)) else 0
  | _, _ => 0

noncomputable def wb : Xi c → ℝ
  | .inl i => bs i.1.card
  | .inr (.inl q) => bp q.1.1 q.1.2.1.card q.1.2.2.card
  | .inr (.inr (.inl q)) => bp q.1.1 q.1.2.1.card q.1.2.2.card
  | .inr (.inr (.inr q)) => bp q.1.1 q.1.2.1.card q.1.2.2.card

variable {F β c ki bs bp}

lemma wu_nonneg (ξ : Xi c) (y : V) : 0 ≤ wu F β c ξ y := by
  rcases ξ with i | q | q | q <;> simp only [wu] <;> (try split_ifs) <;> first | exact le_refl _ | exact zero_le_one | exact Nat.cast_nonneg _ | exact sum_nonneg fun z _ => by split_ifs <;> norm_num

lemma wp_nonneg (ξ : Xi c) (x y : V) : 0 ≤ wp F β c ξ x y := by
  rcases ξ with i | q | q | q <;> simp only [wp] <;> (try split_ifs) <;> first | exact le_refl _ | exact zero_le_one

lemma wk_nonneg (hki : ∀ j, 0 < ki j) (ξ : Xi c) (y : V) : 0 ≤ wk F c ki ξ y := by
  rcases ξ with i | q | q | q <;> simp only [wk] <;> (try split_ifs) <;> first | exact (hki _).le | exact le_refl _

lemma sum_ite_mem' (D Y : Finset V) (f : V → ℝ) : ∑ y ∈ D, (if y ∈ Y then f y else 0) = ∑ y ∈ D ∩ Y, f y := by
  rw [← sum_filter, filter_mem_eq_inter]

lemma T_zero (X Z : Finset V) : T (fun _ _ => (0:ℝ)) X Z = 0 := by simp [T]

lemma Tw1 (i : Ix c) (X Z : Finset V) : T (wp F β c (.inl i)) X Z = 0 := by simp [T, wp]
lemma Tw2 (i : Qx c) (X Z : Finset V) : T (wp F β c (.inr (.inl i))) X Z = 0 := by simp [T, wp]
lemma Tw3 (i : Qx c) (X Z : Finset V) : T (wp F β c (.inr (.inr (.inl i)))) X Z = 0 := by simp [T, wp]

lemma Yc_mem {B : Finset ι} {a : ι} (hac : a ≠ c) (ha : a ∉ B) : c ∉ B.erase c ∧ B.erase c ≠ {c}ᶜ := by
  refine ⟨notMem_erase _ _, fun h => ?_⟩
  have : a ∈ B.erase c := by rw [h]; simp [hac]
  exact ha (mem_of_mem_erase this)

lemma T_wp {q : Qx c} (h1 : c ∈ q.1.2.1) (h2 : c ∈ q.1.2.2) (X Z : Finset V) :
    T (wp F β c (.inr (.inr (.inr q)))) X Z = pr (β q.1.1) (X ∩ Yc F c q.1.2.1) (Z ∩ Yc F c q.1.2.2) := by
  unfold T
  simp only [wp, h1, h2, and_self, if_true]
  rw [pr_eq, ← sum_ite_mem']
  refine sum_congr rfl fun z _ => ?_
  split_ifs
  · rw [← sum_ite_mem']
  · simp

lemma wk_pp (hki : ∀ j, 0 < ki j) (L : Finset V) (hL : ∀ i : Ix c, ((FB F i.1 ∩ L).card : ℝ) ≤ ki i.1.card) (ξ : Xi c) :
    T (wp F β c ξ) L L ≤ ∑ y ∈ L, wk F c ki ξ y := by
  rcases ξ with i | q | q | q
  · simp [wp, wk, T]
  · simp [wp, wk, T]
  · simp [wp, wk, T]
  · by_cases h : c ∈ q.1.2.1 ∧ c ∈ q.1.2.2
    · rw [T_wp h.1 h.2]
      have e1 := hL ⟨_, Yc_mem q.2.1 q.2.2.1⟩
      have e2 := hL ⟨_, Yc_mem q.2.1 q.2.2.2⟩
      simp only [card_erase_of_mem h.1] at e1
      simp only [card_erase_of_mem h.2] at e2
      rw [inter_comm] at e1 e2
      have h3 := pr_le_mul (β := β q.1.1) (X := L ∩ Yc F c q.1.2.1) (Z := L ∩ Yc F c q.1.2.2)
      simp only [wk, h.1, h.2, and_self, if_true]
      by_cases hc : q.1.2.2.card - 1 ≤ q.1.2.1.card - 1
      · simp only [hc, if_true]
        rw [sum_ite_mem', sum_const, nsmul_eq_mul]
        exact h3.trans (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))
      · simp only [hc, if_false]
        rw [sum_ite_mem', sum_const, nsmul_eq_mul, mul_comm]
        rw [mul_comm] at h3
        rw [mul_comm]
        exact h3.trans (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _))
    · have : ∀ x y, wp F β c (.inr (.inr (.inr q))) x y = 0 := fun x y => by simp only [wp, h, if_false]
      simp [T, this, wk, h]

lemma w_psi {k : ℕ} (hk : Fintype.card ι = k) {Xc A : ℝ} {sz sz' es : ℕ → ℝ} {q q' : ι → ℕ → ℕ → ℝ} (hXc : 0 < Xc) (hA : 0 ≤ A) (hbs : ∀ j, 0 < bs j)
    (hki : ∀ j, 0 < ki j)
    (s1 : ∀ j, A * sz j ≤ bs j / Xc) (hsz : ∀ B, ((FB F B).card : ℝ) ≤ sz B.card)
    (hP : ∀ a, a ≠ c → NumP k Xc A sz sz' ki es (q a) (q' a) (bp a))
    (hpr : ∀ a B₁ B₂, a ∉ B₁ → a ∉ B₂ → pr (β a) (FB F B₁) (FB F B₂) ≤ q a B₁.card B₂.card) (ξ : Xi c) :
    Psi (wp F β c ξ) (wk F c ki ξ) A (wu F β c ξ) univ ≤ wb c bs bp ξ / Xc := by
  rcases ξ with i | x | x | x
  · have : Psi (wp F β c (.inl i)) (wk F c ki (.inl i)) A (wu F β c (.inl i)) univ = A * (FB F i.1).card := by
      simp only [Psi, T_sy, Tw1, Tw2, Tw3, wk, wu, add_zero, mul_zero]
      simp
    rw [this]; exact (mul_le_mul_of_nonneg_left (hsz _) hA).trans (s1 _)
  · have hp := hP x.1.1 x.2.1
    by_cases h : c ∈ x.1.2.2
    · have : Psi (wp F β c (.inr (.inl x))) (wk F c ki (.inr (.inl x))) A (wu F β c (.inr (.inl x))) univ = A * pr (β x.1.1) (FB F x.1.2.1) (Yc F c x.1.2.2) := by
        simp only [Psi, T_sy, Tw1, Tw2, Tw3, wk, wu, add_zero, mul_zero, h, if_true]
        rw [sum_ite_mem', univ_inter, sum_comm, ← pr_eq]
      rw [this]
      have h1 := hpr x.1.1 x.1.2.1 (x.1.2.2.erase c) x.2.2.1 (fun hh => x.2.2.2 (mem_of_mem_erase hh))
      rw [card_erase_of_mem h] at h1
      have h2 := hp.p1 x.1.2.1.card (x.1.2.2.card - 1)
      rw [Nat.sub_add_cancel (card_pos.mpr ⟨c, h⟩)] at h2
      exact (mul_le_mul_of_nonneg_left h1 hA).trans h2
    · have : Psi (wp F β c (.inr (.inl x))) (wk F c ki (.inr (.inl x))) A (wu F β c (.inr (.inl x))) univ = 0 := by
        simp only [Psi, T_sy, Tw1, Tw2, Tw3, wk, wu, add_zero, mul_zero, h, if_false, sum_const_zero]
      rw [this]; exact div_nonneg (hp.pos _ _).le hXc.le
  · have hp := hP x.1.1 x.2.1
    by_cases h : c ∈ x.1.2.1
    · have : Psi (wp F β c (.inr (.inr (.inl x)))) (wk F c ki (.inr (.inr (.inl x)))) A (wu F β c (.inr (.inr (.inl x)))) univ = A * pr (β x.1.1) (Yc F c x.1.2.1) (FB F x.1.2.2) := by
        simp only [Psi, T_sy, Tw1, Tw2, Tw3, wk, wu, add_zero, mul_zero, h, if_true]
        rw [sum_ite_mem', univ_inter]; rfl
      rw [this]
      have h1 := hpr x.1.1 (x.1.2.1.erase c) x.1.2.2 (fun hh => x.2.2.1 (mem_of_mem_erase hh)) x.2.2.2
      rw [card_erase_of_mem h] at h1
      have h2 := hp.p1' (x.1.2.1.card - 1) x.1.2.2.card
      rw [Nat.sub_add_cancel (card_pos.mpr ⟨c, h⟩)] at h2
      exact (mul_le_mul_of_nonneg_left h1 hA).trans h2
    · have : Psi (wp F β c (.inr (.inr (.inl x)))) (wk F c ki (.inr (.inr (.inl x)))) A (wu F β c (.inr (.inr (.inl x)))) univ = 0 := by
        simp only [Psi, T_sy, Tw1, Tw2, Tw3, wk, wu, add_zero, mul_zero, h, if_false, sum_const_zero]
      rw [this]; exact div_nonneg (hp.pos _ _).le hXc.le
  · have hp := hP x.1.1 x.2.1
    by_cases h : c ∈ x.1.2.1 ∧ c ∈ x.1.2.2
    · have h1 := hpr x.1.1 (x.1.2.1.erase c) (x.1.2.2.erase c) (fun hh => x.2.2.1 (mem_of_mem_erase hh)) (fun hh => x.2.2.2 (mem_of_mem_erase hh))
      rw [card_erase_of_mem h.1, card_erase_of_mem h.2] at h1
      have hlt : ∀ B : Finset ι, x.1.1 ∉ B → B.card < k := fun B hB => by
        rw [← hk]; exact card_lt_univ_of_notMem hB
      have p1 := card_pos.mpr ⟨c, h.1⟩
      have p2 := card_pos.mpr ⟨c, h.2⟩
      have h2 := hp.p2 (x.1.2.1.card - 1) (x.1.2.2.card - 1) (by have := hlt _ x.2.2.1; omega) (by have := hlt _ x.2.2.2; omega)
      rw [Nat.sub_add_cancel (card_pos.mpr ⟨c, h.1⟩), Nat.sub_add_cancel (card_pos.mpr ⟨c, h.2⟩)] at h2
      refine le_trans ?_ h2
      unfold Psi
      have e1 : T (sy (wp F β c (.inr (.inr (.inr x))))) univ univ = 2 * pr (β x.1.1) (Yc F c x.1.2.1) (Yc F c x.1.2.2) := by
        rw [T_sy, T_wp h.1 h.2, univ_inter, univ_inter]; ring
      rw [e1]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hA) (mul_le_mul_of_nonneg_left (by unfold Yc; linarith) (sq_nonneg _))
      simp only [wu, wk, h.1, h.2, and_self, if_true, zero_add]
      have z1 := hsz (x.1.2.1.erase c)
      have z2 := hsz (x.1.2.2.erase c)
      rw [card_erase_of_mem h.1] at z1
      rw [card_erase_of_mem h.2] at z2
      split_ifs
      · rw [sum_ite_mem', univ_inter, sum_const, nsmul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left z1 (hki _).le
      · rw [sum_ite_mem', univ_inter, sum_const, nsmul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left z2 (hki _).le
    · have h0 : ∀ a b, wp F β c (.inr (.inr (.inr x))) a b = 0 := fun a b => by simp only [wp, h, if_false]
      have : Psi (wp F β c (.inr (.inr (.inr x)))) (wk F c ki (.inr (.inr (.inr x)))) A (wu F β c (.inr (.inr (.inr x)))) univ = 0 := by
        simp only [Psi, T, sy, h0, wk, wu, h, if_false, add_zero, sum_const_zero, mul_zero]
      rw [this]; exact div_nonneg (hp.pos _ _).le hXc.le

/-- what a small total cost means for the single constraints -/
lemma w_phi {D : Finset V} (hw : ∀ ξ : Xi c, Phi (wp F β c ξ) (wu F β c ξ) D ≤ wb c bs bp ξ) :
    (∀ B, c ∉ B → B ≠ {c}ᶜ → ((D ∩ FB F B).card : ℝ) ≤ bs B.card) ∧
    ∀ a B₁ B₂, a ≠ c → a ∉ B₁ → a ∉ B₂ →
      (c ∈ B₂ → pr (β a) (FB F B₁) (D ∩ Yc F c B₂) ≤ bp a B₁.card B₂.card) ∧
      (c ∈ B₁ → pr (β a) (D ∩ Yc F c B₁) (FB F B₂) ≤ bp a B₁.card B₂.card) ∧
      (c ∈ B₁ → c ∈ B₂ → pr (β a) (D ∩ Yc F c B₁) (D ∩ Yc F c B₂) ≤ bp a B₁.card B₂.card) := by
  constructor
  · intro B h1 h2
    have := hw (.inl ⟨B, h1, h2⟩)
    simp only [Phi, Tw1, Tw2, Tw3, wu, wb, add_zero] at this
    rw [sum_ite_mem'] at this
    simpa using this
  · intro a B₁ B₂ h1 h2 h3
    refine ⟨fun hc => ?_, fun hc => ?_, fun hc hc' => ?_⟩
    · have := hw (.inr (.inl ⟨(a, B₁, B₂), h1, h2, h3⟩))
      simp only [Phi, Tw1, Tw2, Tw3, wu, wb, add_zero, hc, if_true] at this
      rw [sum_ite_mem', sum_comm, ← pr_eq] at this
      exact this
    · have := hw (.inr (.inr (.inl ⟨(a, B₁, B₂), h1, h2, h3⟩)))
      simp only [Phi, Tw1, Tw2, Tw3, wu, wb, add_zero, hc, if_true] at this
      rw [sum_ite_mem'] at this
      exact this
    · have := hw (.inr (.inr (.inr ⟨(a, B₁, B₂), h1, h2, h3⟩)))
      unfold Phi at this
      rw [T_wp hc hc'] at this
      simp only [wu, wb, sum_const_zero, zero_add] at this
      exact this
end weights

end Decomp
