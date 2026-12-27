import DirectedDecomposition.Walks

/-! Costs of deleted sets, the growth lemma and the combination lemma (section 4, Lemmas 1 and 2). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V]

noncomputable def T (s : V → V → ℝ) (X Y : Finset V) : ℝ := ∑ x ∈ X, ∑ y ∈ Y, s x y

variable {s p : V → V → ℝ} {X Y Z : Finset V}

lemma T_nonneg (h : ∀ x y, 0 ≤ s x y) : 0 ≤ T s X Y := sum_nonneg fun x _ => sum_nonneg fun y _ => h x y
lemma T_unionl (h : Disjoint X Y) : T s (X ∪ Y) Z = T s X Z + T s Y Z := by unfold T; rw [sum_union h]
lemma T_unionr (h : Disjoint X Y) : T s Z (X ∪ Y) = T s Z X + T s Z Y := by
  unfold T; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => sum_union h
lemma T_mono {X' Y' : Finset V} (h : ∀ x y, 0 ≤ s x y) (hX : X ⊆ X') (hY : Y ⊆ Y') : T s X Y ≤ T s X' Y' := by
  unfold T
  calc _ ≤ ∑ x ∈ X, ∑ y ∈ Y', s x y := sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hY fun y _ _ => h x y
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hX fun x _ _ => sum_nonneg fun y _ => h x y
lemma T_swap : T s X Y = ∑ y ∈ Y, ∑ x ∈ X, s x y := sum_comm
lemma T_symm (h : ∀ x y, s x y = s y x) : T s X Y = T s Y X := by
  rw [T_swap]; unfold T; exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => h x y

def sy (p : V → V → ℝ) (x y : V) : ℝ := p x y + p y x
lemma T_sy : T (sy p) X Y = T p X Y + T p Y X := by
  have : T p Y X = ∑ x ∈ X, ∑ y ∈ Y, p y x := T_swap
  rw [this]; unfold T sy; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => sum_add_distrib

/-- cost of a deleted set -/
noncomputable def Phi (p : V → V → ℝ) (u : V → ℝ) (D : Finset V) : ℝ := ∑ y ∈ D, u y + T p D D
lemma alg {A a₁ a₂ lam δ uL kL u1 u2 LL p1 p2 l1 l2 r21 uq kq ur kr x1 x2 x3 x4 x5 bb bc cc rl ub uc d : ℝ}
    (ha1 : 0 ≤ a₁) (ha2 : 0 ≤ a₂) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hA1 : a₁ + lam + δ ≤ A) (hA2 : a₂ + δ ≤ A) (hLL : LL ≤ kL)
    (hw : uL + kL + A * rl ≤ lam * (ub + A * (bb + bc)) + δ * (ub + uc + A * (bb + 2 * bc + cc)))
    (hc1 : u1 + l1 + a₂ * r21 + p1 ≤ a₁ * (uq + x1 + a₂ * x3 + kq) + a₁^2 * x4)
    (hc2 : u2 + l2 + d + p2 ≤ a₂ * (ur + x2 + r21 + kr) + a₂^2 * x5)
    (g1 : uq + kq ≤ ub) (g2 : ur + kr ≤ uc) (t1 : x1 + x2 ≤ rl) (t2 : x3 ≤ bc) (t3 : x4 ≤ bb) (t4 : x5 ≤ cc)
    (n1 : 0 ≤ x1) (n2 : 0 ≤ x2) (n3 : 0 ≤ x3) (m1 : 0 ≤ bb) (m2 : 0 ≤ bc) (m3 : 0 ≤ cc) (k1 : 0 ≤ ub) (k2 : 0 ≤ uc) :
    uL + u1 + u2 + LL + p1 + p2 + l1 + l2 + d ≤ A * (ub + uc) + A^2 * (bb + 2 * bc + cc) := by
  have hA0 : 0 ≤ A := by linarith
  have q1 : a₁ * (uq + kq) ≤ a₁ * ub := mul_le_mul_of_nonneg_left g1 ha1
  have q2 : a₂ * (ur + kr) ≤ a₂ * uc := mul_le_mul_of_nonneg_left g2 ha2
  have q3 : a₁ * x1 ≤ A * x1 := mul_le_mul_of_nonneg_right (by linarith) n1
  have q3' : a₂ * x2 ≤ A * x2 := mul_le_mul_of_nonneg_right (by linarith) n2
  have q3'' : A * (x1 + x2) ≤ A * rl := mul_le_mul_of_nonneg_left t1 hA0
  have q4 : a₁ * a₂ * x3 ≤ a₁ * a₂ * bc := mul_le_mul_of_nonneg_left t2 (by positivity)
  have q5 : a₁^2 * x4 ≤ a₁^2 * bb := mul_le_mul_of_nonneg_left t3 (by positivity)
  have q6 : a₂^2 * x5 ≤ a₂^2 * cc := mul_le_mul_of_nonneg_left t4 (by positivity)
  have r1 : (lam + δ + a₁) * ub ≤ A * ub := mul_le_mul_of_nonneg_right (by linarith) k1
  have r2 : (δ + a₂) * uc ≤ A * uc := mul_le_mul_of_nonneg_right (by linarith) k2
  have z1 : a₁ * a₁ ≤ a₁ * A := mul_le_mul_of_nonneg_left (by linarith) ha1
  have z2 : (a₁ + lam + δ) * A ≤ A * A := mul_le_mul_of_nonneg_right hA1 hA0
  have z3 : a₁ * a₂ ≤ a₁ * A := mul_le_mul_of_nonneg_left (by linarith) ha1
  have z4 : δ * A ≤ A * A := mul_le_mul_of_nonneg_right (by linarith) hA0
  have z5 : a₂ * a₂ ≤ a₂ * A := mul_le_mul_of_nonneg_left (by linarith) ha2
  have z6 : (a₂ + δ) * A ≤ A * A := mul_le_mul_of_nonneg_right hA2 hA0
  have c1 : lam * A + δ * A + a₁^2 ≤ A^2 := by linarith [sq a₁, sq A]
  have c2 : lam * A + 2 * (δ * A) + a₁ * a₂ ≤ 2 * A^2 := by linarith [sq A]
  have c3 : δ * A + a₂^2 ≤ A^2 := by linarith [sq a₂, sq A]
  have r3 := mul_le_mul_of_nonneg_right c1 m1
  have r4 := mul_le_mul_of_nonneg_right c2 m2
  have r5 := mul_le_mul_of_nonneg_right c3 m3
  linarith

theorem growth {w : V → ℝ} (hw : ∀ y, 0 ≤ w y) {B : ℕ → Finset V} (hB : ∀ n, B n ⊆ B (n+1)) {R : Finset V} (hR : ∀ n, B n ⊆ R)
    {I : Finset ℕ} (h0 : 0 ∉ I) {a : ℕ} (ha : a ≤ I.card) {lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 < τ)
    (hpow : (1 + τ) < τ * (1 + lam)^a) :
    ∃ r ∈ I, ∑ y ∈ B r \ B (r-1), w y ≤ lam * (∑ y ∈ B (r-1), w y + τ * ∑ y ∈ R, w y) := by
  by_contra hcon
  push_neg at hcon
  set W := ∑ y ∈ R, w y with hW
  have hW0 : 0 ≤ W := sum_nonneg fun y _ => hw y
  have hle : ∀ n, ∑ y ∈ B n, w y ≤ W := fun n => sum_le_sum_of_subset_of_nonneg (hR n) fun y _ _ => hw y
  have h1l : (1:ℝ) ≤ 1 + lam := by linarith
  have key : ∀ n, τ * W * (1+lam)^((I.filter (· ≤ n)).card) ≤ ∑ y ∈ B n, w y + τ * W := by
    intro n
    induction n with
    | zero =>
      have : I.filter (· ≤ 0) = ∅ := by
        ext i; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hi h; have : i = 0 := by omega
        subst this; exact h0 hi
      rw [this]; simp; exact sum_nonneg fun y _ => hw y
    | succ n ih =>
      have hd : ∑ y ∈ B (n+1) \ B n, w y + ∑ y ∈ B n, w y = ∑ y ∈ B (n+1), w y := sum_sdiff (hB n)
      have hd0 : 0 ≤ ∑ y ∈ B (n+1) \ B n, w y := sum_nonneg fun y _ => hw y
      by_cases hn : n+1 ∈ I
      · have hc := hcon (n+1) hn
        simp only [Nat.add_sub_cancel] at hc
        have e : (I.filter (· ≤ n+1)) = insert (n+1) (I.filter (· ≤ n)) := by
          ext i; simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨h1, h2⟩; by_cases h : i = n+1
            · exact Or.inl h
            · exact Or.inr ⟨h1, by omega⟩
          · rintro (h | ⟨h1, h2⟩)
            · subst h; exact ⟨hn, le_refl _⟩
            · exact ⟨h1, by omega⟩
        rw [e, card_insert_of_notMem (by simp), pow_succ]
        have := mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1 + lam)
        nlinarith
      · have e : (I.filter (· ≤ n+1)) = I.filter (· ≤ n) := by
          ext i; simp only [mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; by_contra h; have : i = n+1 := by omega
            subst this; exact hn h1
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        rw [e]; linarith
  have hk := key (I.sup id)
  have e : I.filter (· ≤ I.sup id) = I := filter_true_of_mem fun i hi => le_sup (f := id) hi
  rw [e] at hk
  have hp : (1+lam)^a ≤ (1+lam)^I.card := pow_le_pow_right₀ h1l ha
  have hIne : I.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl
    have : a = 0 := by simpa using ha
    subst this; simp at hpow; linarith
  rcases hW0.lt_or_eq with hpos | hz
  · have := hle (I.sup id)
    have h3 : (1+τ) * W < τ * (1+lam)^a * W := mul_lt_mul_of_pos_right hpow hpos
    have h4 : τ * W * (1+lam)^a ≤ τ * W * (1+lam)^I.card := mul_le_mul_of_nonneg_left hp (by positivity)
    nlinarith
  · obtain ⟨r, hr⟩ := hIne
    have h1 := hcon r hr
    have h2 : ∑ y ∈ B r \ B (r-1), w y ≤ W := sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (hR r)) fun y _ _ => hw y
    have h3 : 0 ≤ ∑ y ∈ B (r-1), w y := sum_nonneg fun y _ => hw y
    rw [← hz] at h1 h2
    nlinarith [mul_nonneg hl h3]

/-! ### combination with a cost function on the vertices -/


/-- allowed cost for a region -/
noncomputable def Psi (p : V → V → ℝ) (κ : V → ℝ) (a : ℝ) (u : V → ℝ) (R : Finset V) : ℝ :=
  a * ∑ y ∈ R, (u y + κ y) + a^2 * T (sy p) R R

lemma Psi_mono {κ : V → ℝ} {a a' : ℝ} {u : V → ℝ} {R R' : Finset V} (hp : ∀ x y, 0 ≤ p x y) (hκ : ∀ y, 0 ≤ κ y) (hu : ∀ y, 0 ≤ u y)
    (ha : 0 ≤ a) (h : a ≤ a') (hR : R ⊆ R') : Psi p κ a u R ≤ Psi p κ a' u R' := by
  unfold Psi
  have h1 : ∑ y ∈ R, (u y + κ y) ≤ ∑ y ∈ R', (u y + κ y) :=
    sum_le_sum_of_subset_of_nonneg hR fun y _ _ => add_nonneg (hu y) (hκ y)
  have h0 : 0 ≤ ∑ y ∈ R, (u y + κ y) := sum_nonneg fun y _ => add_nonneg (hu y) (hκ y)
  have hs : ∀ x y, 0 ≤ sy p x y := fun x y => add_nonneg (hp _ _) (hp _ _)
  have h2 : T (sy p) R R ≤ T (sy p) R' R' := T_mono hs hR hR
  have h3 : 0 ≤ T (sy p) R R := T_nonneg hs
  have : a^2 ≤ a'^2 := by nlinarith
  exact add_le_add (mul_le_mul h h1 h0 (ha.trans h)) (mul_le_mul this h2 h3 (by positivity))

theorem combine {κ : V → ℝ} {A a₁ a₂ lam δ : ℝ} {u : V → ℝ} {R B Q L R₂ : Finset V} {P₁ P₂ : Finset V → Prop}
    (hp : ∀ x y, 0 ≤ p x y) (hκ : ∀ y, 0 ≤ κ y) (hu : ∀ y, 0 ≤ u y)
    (hBR : B ⊆ R) (hQB : Q ⊆ B) (hLR : L ⊆ R) (hRR : R₂ ⊆ R) (hLB : Disjoint L B) (hRB : Disjoint R₂ B)
    (hLR2 : Disjoint L R₂) (hLL : T p L L ≤ ∑ y ∈ L, κ y)
    (ha1 : 0 ≤ a₁) (ha2 : 0 ≤ a₂) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hA1 : a₁ + lam + δ ≤ A) (hA2 : a₂ + δ ≤ A)
    (hw : ∑ y ∈ L, (u y + κ y) + A * T (sy p) R L ≤
      lam * (∑ y ∈ B, (u y + κ y) + A * T (sy p) R B) + δ * (∑ y ∈ R, (u y + κ y) + A * T (sy p) R R))
    (h1 : ∀ u : V → ℝ, (∀ y, 0 ≤ u y) → ∃ D ⊆ Q, P₁ D ∧ Phi p u D ≤ Psi p κ a₁ u Q)
    (h2 : ∀ u : V → ℝ, (∀ y, 0 ≤ u y) → ∃ D ⊆ R₂, P₂ D ∧ Phi p u D ≤ Psi p κ a₂ u R₂) :
    ∃ D₁ D₂, D₁ ⊆ Q ∧ D₂ ⊆ R₂ ∧ P₁ D₁ ∧ P₂ D₂ ∧ Phi p u (L ∪ D₁ ∪ D₂) ≤ Psi p κ A u R := by
  have hs : ∀ x y, 0 ≤ sy p x y := fun x y => add_nonneg (hp _ _) (hp _ _)
  have hsy : ∀ x y, sy p x y = sy p y x := fun x y => add_comm _ _
  obtain ⟨D₁, hD1, hP1, hc1⟩ := h1 (fun y => u y + ∑ v ∈ L, sy p v y + a₂ * ∑ v ∈ R₂, sy p v y)
    (fun y => add_nonneg (add_nonneg (hu y) (sum_nonneg fun v _ => hs _ _)) (mul_nonneg ha2 (sum_nonneg fun v _ => hs _ _)))
  obtain ⟨D₂, hD2, hP2, hc2⟩ := h2 (fun y => u y + ∑ v ∈ L, sy p v y + ∑ v ∈ D₁, sy p v y)
    (fun y => add_nonneg (add_nonneg (hu y) (sum_nonneg fun v _ => hs _ _)) (sum_nonneg fun v _ => hs _ _))
  refine ⟨D₁, D₂, hD1, hD2, hP1, hP2, ?_⟩
  have dLQ : Disjoint L Q := disjoint_of_subset_right hQB hLB
  have d1 : Disjoint L D₁ := disjoint_of_subset_right hD1 dLQ
  have dQR : Disjoint Q R₂ := (disjoint_of_subset_right hQB hRB).symm
  have d2 : Disjoint D₁ D₂ := disjoint_of_subset_left hD1 (disjoint_of_subset_right hD2 dQR)
  have d3 : Disjoint L D₂ := disjoint_of_subset_right hD2 hLR2
  have d4 : Disjoint (L ∪ D₁) D₂ := disjoint_union_left.mpr ⟨d3, d2⟩
  have e1 : Phi p u (L ∪ D₁ ∪ D₂) = ∑ y ∈ L, u y + ∑ y ∈ D₁, u y + ∑ y ∈ D₂, u y + T p L L + T p D₁ D₁ + T p D₂ D₂
      + T (sy p) L D₁ + T (sy p) L D₂ + T (sy p) D₁ D₂ := by
    unfold Phi
    rw [sum_union d4, sum_union d1, T_unionl d4, T_unionl d1, T_unionr d4, T_unionr d1, T_unionr d4, T_unionr d1, T_unionr d4, T_unionr d1, T_sy, T_sy, T_sy]
    ring
  have f1 : ∀ X : Finset V, ∑ y ∈ X, (u y + ∑ v ∈ L, sy p v y + a₂ * ∑ v ∈ R₂, sy p v y) = ∑ y ∈ X, u y + T (sy p) L X + a₂ * T (sy p) R₂ X := by
    intro X; rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← T_swap, ← T_swap]
  have f2 : ∀ X : Finset V, ∑ y ∈ X, (u y + ∑ v ∈ L, sy p v y + ∑ v ∈ D₁, sy p v y) = ∑ y ∈ X, u y + T (sy p) L X + T (sy p) D₁ X := by
    intro X; rw [sum_add_distrib, sum_add_distrib, ← T_swap, ← T_swap]
  unfold Phi Psi at hc1 hc2
  rw [f1, sum_add_distrib, f1] at hc1
  rw [f2, sum_add_distrib, f2] at hc2
  rw [e1]; unfold Psi
  set C := R \ B with hC
  have hRe : R = B ∪ C := by rw [hC]; exact (union_sdiff_of_subset hBR).symm
  have dBC : Disjoint B C := disjoint_sdiff
  have hLC : L ⊆ C := fun v hv => mem_sdiff.mpr ⟨hLR hv, fun h => disjoint_left.mp hLB hv h⟩
  have hRC : R₂ ⊆ C := fun v hv => mem_sdiff.mpr ⟨hRR hv, fun h => disjoint_left.mp hRB hv h⟩
  have hnn : ∀ y, 0 ≤ u y + κ y := fun y => add_nonneg (hu y) (hκ y)
  have g1 : ∑ y ∈ Q, (u y + κ y) ≤ ∑ y ∈ B, (u y + κ y) := sum_le_sum_of_subset_of_nonneg hQB fun y _ _ => hnn y
  have g2 : ∑ y ∈ R₂, (u y + κ y) ≤ ∑ y ∈ C, (u y + κ y) := sum_le_sum_of_subset_of_nonneg hRC fun y _ _ => hnn y
  have g3 : ∑ y ∈ R, (u y + κ y) = ∑ y ∈ B, (u y + κ y) + ∑ y ∈ C, (u y + κ y) := by
    rw [← sum_union dBC, ← hRe]
  have t1 : T (sy p) L Q + T (sy p) L R₂ ≤ T (sy p) R L := by
    rw [← T_unionr dQR, T_symm hsy (X := R)]; exact T_mono hs (Subset.refl _) (union_subset (hQB.trans hBR) hRR)
  have t2 : T (sy p) R₂ Q ≤ T (sy p) B C := by rw [T_symm hsy]; exact T_mono hs hQB hRC
  have t3 : T (sy p) Q Q ≤ T (sy p) B B := T_mono hs hQB hQB
  have t4 : T (sy p) R₂ R₂ ≤ T (sy p) C C := T_mono hs hRC hRC
  have t5 : T (sy p) R B = T (sy p) B B + T (sy p) B C := by
    conv_lhs => rw [hRe]
    rw [T_unionl dBC, T_symm hsy (X := C)]
  have t6 : T (sy p) R R = T (sy p) B B + 2 * T (sy p) B C + T (sy p) C C := by
    conv_lhs => rw [hRe]
    rw [T_unionl dBC, T_unionr dBC, T_unionr dBC, T_symm hsy (X := C) (Y := B)]; ring
  have t7 : T (sy p) D₁ R₂ = T (sy p) R₂ D₁ := T_symm hsy
  have n1 : 0 ≤ T (sy p) L Q := T_nonneg hs
  have n2 : 0 ≤ T (sy p) L R₂ := T_nonneg hs
  have n3 : 0 ≤ T (sy p) R₂ Q := T_nonneg hs
  have n4 : 0 ≤ T (sy p) Q Q := T_nonneg hs
  have n5 : 0 ≤ T (sy p) R₂ R₂ := T_nonneg hs
  have m1 : 0 ≤ T (sy p) B B := T_nonneg hs
  have m2 : 0 ≤ T (sy p) B C := T_nonneg hs
  have m3 : 0 ≤ T (sy p) C C := T_nonneg hs
  have k1 : 0 ≤ ∑ y ∈ B, (u y + κ y) := sum_nonneg fun y _ => hnn y
  have k2 : 0 ≤ ∑ y ∈ C, (u y + κ y) := sum_nonneg fun y _ => hnn y
  rw [t5, t6, g3] at hw
  rw [t6, g3]
  have g1' : ∑ y ∈ Q, u y + ∑ y ∈ Q, κ y ≤ ∑ y ∈ B, (u y + κ y) := by rw [← sum_add_distrib]; exact g1
  have g2' : ∑ y ∈ R₂, u y + ∑ y ∈ R₂, κ y ≤ ∑ y ∈ C, (u y + κ y) := by rw [← sum_add_distrib]; exact g2
  have hw' : ∑ y ∈ L, u y + ∑ y ∈ L, κ y = ∑ y ∈ L, (u y + κ y) := by rw [← sum_add_distrib]
  rw [t7] at hc2
  rw [← hw'] at hw
  exact alg ha1 ha2 hlam hδ hA1 hA2 hLL hw hc1 hc2 g1' g2' t1 t2 t3 t4 n1 n2 n3 m1 m2 m3 k1 k2

end Decomp
