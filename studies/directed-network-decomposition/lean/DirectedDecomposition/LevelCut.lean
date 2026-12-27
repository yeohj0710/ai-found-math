import DirectedDecomposition.Cost

/-! One cut at a level, with repairs around protected vertices (section 4). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V] {I : Type*} [Fintype I] {G : V → V → Prop} {t : Bool} {R S P A₀ : Finset V} {x y z : V}
  {Y : I → Finset V}

/-- an increasing family of sets which arcs of direction `t` cross one level at a time -/
structure Fam (G : V → V → Prop) (t : Bool) (R : Finset V) (U : ℕ → Finset V) : Prop where
  mono : ∀ n, U n ⊆ U (n+1)
  sub : ∀ n, U n ⊆ R
  step : ∀ n, ∀ u ∈ U n, ∀ y ∈ R, adj G t u y → y ∈ U (n+1)

variable {U : ℕ → Finset V}

lemma Fam.le (hU : Fam G t R U) {n m : ℕ} (h : n ≤ m) : U n ⊆ U m := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact ih.trans (hU.mono _)

lemma Fam.ball (x : V) : Fam G t R (ball G t R x) :=
  ⟨fun _ => ball_mono_succ, fun _ => ball_sub, fun _ _ hu _ hy ha => step_mem hu hy ha⟩

noncomputable def lv (U : ℕ → Finset V) (r : ℕ) : Finset V := U r \ U (r-1)

lemma count_lv (hU : Fam G t R U) (F : Finset V) {c : ℝ} {m : ℕ} {J : Finset ℕ}
    (hJ : ∀ r ∈ J, 1 ≤ r ∧ r ≤ m ∧ c ≤ ((F ∩ lv U r).card : ℝ)) :
    (J.card : ℝ) * c ≤ ((F ∩ U m).card : ℝ) := by
  have hd : ∀ r ∈ J, ∀ r' ∈ J, r ≠ r' → Disjoint (F ∩ lv U r) (F ∩ lv U r') := by
    intro r hr r' hr' h
    refine disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right ?_)
    have h1 := (hJ r hr).1; have h2 := (hJ r' hr').1
    rw [disjoint_left]; intro v hv hv'
    simp only [lv, mem_sdiff] at hv hv'
    rcases Nat.lt_or_gt_of_ne h with hlt | hlt
    · exact hv'.2 (hU.le (by omega) hv.1)
    · exact hv.2 (hU.le (by omega) hv'.1)
  have hsub : J.biUnion (fun r => F ∩ lv U r) ⊆ F ∩ U m := by
    intro v hv; simp only [mem_biUnion, mem_inter, lv, mem_sdiff] at hv ⊢
    obtain ⟨r, hr, hF, hb, _⟩ := hv
    exact ⟨hF, hU.le (hJ r hr).2.1 hb⟩
  have h1 := card_le_card hsub
  rw [card_biUnion hd] at h1
  calc (J.card : ℝ) * c = ∑ r ∈ J, c := by simp
    _ ≤ ∑ r ∈ J, ((F ∩ lv U r).card : ℝ) := sum_le_sum fun r hr => (hJ r hr).2.2
    _ = ((∑ r ∈ J, (F ∩ lv U r).card : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ _ := by exact_mod_cast h1

def Settled (G : V → V → Prop) (Y : I → Finset V) (P A₀ : Finset V) (ty : Bool) (b₁ : ℕ) (Ms : I → ℝ) (θs : ℝ) (R : Finset V) : Prop :=
  ∀ z ∈ R, z ∈ A₀ → (∀ i, ((Y i ∩ ball G ty R z b₁).card : ℝ) ≤ Ms i) ∧ ((P ∩ ball G ty R z b₁).card : ℝ) ≤ θs

lemma Settled.mono {ty : Bool} {b₁ : ℕ} {Ms : I → ℝ} {θs : ℝ} (h : Settled G Y P A₀ ty b₁ Ms θs R) (hS : S ⊆ R) :
    Settled G Y P A₀ ty b₁ Ms θs S := by
  intro z hz hA
  obtain ⟨h1, h2⟩ := h z (hS hz) hA
  have hb := ball_region_mono (G := G) (t := ty) (x := z) (n := b₁) hS
  exact ⟨fun i => le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hb)) (h1 i),
    le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hb)) h2⟩

lemma repair {Leaf : Finset V → Prop} {ty : Bool} {b₁ : ℕ} {Ms κs : I → ℝ} {θs : ℝ} (hκ : ∀ i, 0 ≤ κs i)
    (hnum : ∀ z ∈ A₀, (∀ i, 0 < κs i) ∧ θs + ∑ i, Ms i / κs i < b₁)
    (hleaf : ∀ W : Finset V, (∀ i, ((Y i ∩ W).card : ℝ) ≤ Ms i) → ((P ∩ W).card : ℝ) ≤ θs → Leaf W)
    (Z : Finset V) : Z ⊆ P ∩ A₀ → Settled G Y P A₀ ty b₁ Ms θs R →
    ∃ U Λ : Finset V, U ⊆ R ∧ Λ ⊆ R ∧ Disjoint Λ P ∧ (∀ i, ((Y i ∩ Λ).card : ℝ) ≤ Z.card * κs i) ∧ (∀ z ∈ Z, z ∈ R → z ∈ U) ∧
      ∀ D, Split G Leaf (R \ (U ∪ Λ)) D → Split G Leaf R (Λ ∪ D) := by
  induction Z using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨∅, ∅, empty_subset _, empty_subset _, disjoint_empty_left _, by simp, by simp, fun D h => by simpa using h⟩
  | insert z Z hz ih =>
    intro hZ hR
    obtain ⟨U, Λ, hU, hΛ, hΛP, hcard, hin, hsp⟩ := ih (fun v hv => hZ (mem_insert_of_mem hv)) hR
    have hzP : z ∈ P ∩ A₀ := hZ (mem_insert_self _ _)
    have hcardZ : ((insert z Z).card : ℝ) = Z.card + 1 := by rw [card_insert_of_notMem hz]; push_cast; ring
    by_cases hzX : z ∈ R \ (U ∪ Λ)
    · set X := R \ (U ∪ Λ) with hX
      obtain ⟨hκ0, hn⟩ := hnum z (mem_inter.mp hzP).2
      obtain ⟨hs1, hs2⟩ := (hR.mono (sdiff_subset : X ⊆ R)) z hzX (mem_inter.mp hzP).2
      have hF := Fam.ball (G := G) (t := ty) (R := X) z
      have hex : ∃ r, 1 ≤ r ∧ r ≤ b₁ ∧ Disjoint (lv (ball G ty X z) r) P ∧ ∀ i, ((Y i ∩ lv (ball G ty X z) r).card : ℝ) ≤ κs i := by
        by_contra hcon
        set J := Icc 1 b₁
        set J1 := J.filter (fun r => ¬ Disjoint (lv (ball G ty X z) r) P)
        set J2 : I → Finset ℕ := fun i => J.filter (fun r => κs i ≤ ((Y i ∩ lv (ball G ty X z) r).card : ℝ))
        have hcov : J ⊆ J1 ∪ univ.biUnion J2 := by
          intro r hr
          have hr' := mem_Icc.mp hr
          by_cases hd : Disjoint (lv (ball G ty X z) r) P
          · have : ∃ i, ¬ ((Y i ∩ lv (ball G ty X z) r).card : ℝ) ≤ κs i := by
              by_contra h; exact hcon ⟨r, hr'.1, hr'.2, hd, fun i => by by_contra h'; exact h ⟨i, h'⟩⟩
            obtain ⟨i, hi⟩ := this
            exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hr, (not_le.mp hi).le⟩⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨hr, hd⟩)
        have c1 : (J1.card : ℝ) * 1 ≤ ((P ∩ ball G ty X z b₁).card : ℝ) := by
          refine count_lv hF P fun r hr => ?_
          obtain ⟨hr, hd⟩ := mem_filter.mp hr
          have hr' := mem_Icc.mp hr
          refine ⟨hr'.1, hr'.2, ?_⟩
          rw [not_disjoint_iff] at hd
          obtain ⟨v, hv, hvP⟩ := hd
          have : 0 < (P ∩ lv (ball G ty X z) r).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvP, hv⟩⟩
          exact_mod_cast this
        have c2 : ∀ i, ((J2 i).card : ℝ) ≤ Ms i / κs i := by
          intro i
          rw [le_div_iff₀ (hκ0 i)]
          refine le_trans (count_lv hF (Y i) (m := b₁) fun r hr => ?_) (hs1 i)
          obtain ⟨hr, hd⟩ := mem_filter.mp hr
          have hr' := mem_Icc.mp hr
          exact ⟨hr'.1, hr'.2, hd⟩
        have c4 : (J.card : ℝ) ≤ J1.card + ∑ i, ((J2 i).card : ℝ) := by
          have := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
          exact_mod_cast this
        have c5 : J.card = b₁ := by simp [J]
        have c6 := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => c2 i
        rw [c5] at c4; linarith
      obtain ⟨r, hr1, hr2, hdP, hdκ⟩ := hex
      set W := ball G ty X z (r-1) with hW
      set Lz := lv (ball G ty X z) r with hLz
      have hWX : W ⊆ X := ball_sub
      have hLX : Lz ⊆ X := sdiff_subset.trans ball_sub
      have hWsub : W ⊆ ball G ty X z b₁ := ball_mono (by omega)
      refine ⟨U ∪ W, Λ ∪ Lz, union_subset hU (hWX.trans sdiff_subset), union_subset hΛ (hLX.trans sdiff_subset),
        disjoint_union_left.mpr ⟨hΛP, hdP⟩, ?_, ?_, ?_⟩
      · intro i
        have : ((Y i ∩ (Λ ∪ Lz)).card : ℝ) ≤ (Y i ∩ Λ).card + (Y i ∩ Lz).card := by
          rw [inter_union_distrib_left]; exact_mod_cast card_union_le _ _
        rw [hcardZ]; linarith [hcard i, hdκ i]
      · intro v hv hvR
        rcases mem_insert.mp hv with rfl | hv
        · exact mem_union_right _ (self_mem hzX)
        · exact mem_union_left _ (hin v hv hvR)
      · intro D hD
        have hball : W ∪ Lz = ball G ty X z r := union_sdiff_of_subset (ball_mono (by omega))
        have hX' : R \ (U ∪ W ∪ (Λ ∪ Lz)) = X \ (W ∪ Lz) := by
          ext v; simp only [hX, mem_sdiff, mem_union]; tauto
        rw [hX'] at hD
        have hWleaf : Split G Leaf W ∅ := Split.done W (hleaf W (fun i => le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hWsub)) (hs1 i))
          (le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hWsub)) hs2))
        have hcut := Split.cut (G := G) (Leaf := Leaf) ty W Lz (X \ (W ∪ Lz)) ∅ D disjoint_sdiff
          (disjoint_sdiff.mono_left subset_union_left) (disjoint_sdiff.mono_left subset_union_right)
          (by
            intro u hu y hy ha
            rw [hball] at hy
            have := step_mem hu (mem_sdiff.mp hy).1 ha
            rw [Nat.sub_add_cancel hr1] at this
            exact (mem_sdiff.mp hy).2 this) hWleaf hD
        rw [union_sdiff_of_subset (union_subset hWX hLX)] at hcut
        have := hsp _ hcut
        have e : Λ ∪ (Lz ∪ ∅ ∪ D) = Λ ∪ Lz ∪ D := by rw [union_empty, union_assoc]
        rwa [e] at this
    · refine ⟨U, Λ, hU, hΛ, hΛP, ?_, ?_, hsp⟩
      · intro i; rw [hcardZ]; linarith [hcard i, hκ i]
      · intro v hv hvR
        rcases mem_insert.mp hv with rfl | hv
        · by_contra hvU
          have : v ∈ Λ := by
            by_contra hvΛ; exact hzX (mem_sdiff.mpr ⟨hvR, by simp [hvU, hvΛ]⟩)
          exact disjoint_left.mp hΛP this (mem_inter.mp hzP).1
        · exact hin v hv hvR

/-- a region can be split into good leaves at bounded cost -/
def Solv (G : V → V → Prop) (Y : I → Finset V) (P : Finset V) (Leaf : Finset V → Prop) (p : V → V → ℝ) (κ : V → ℝ) (κs : I → ℝ)
    (R : Finset V) (a K : ℝ) : Prop :=
  ∀ u : V → ℝ, (∀ y, 0 ≤ u y) → ∃ D ⊆ R, (∃ E ⊆ R, Disjoint E P ∧ (∀ i, ((Y i ∩ E).card : ℝ) ≤ K * κs i) ∧ Disjoint D P ∧ Split G Leaf R (D ∪ E)) ∧
    Phi p u D ≤ Psi p κ a u R

variable {Leaf : Finset V → Prop} {p : V → V → ℝ} {κ : V → ℝ} {κs : I → ℝ} {a a' K K' : ℝ}

lemma Solv.mono (hp : ∀ x y, 0 ≤ p x y) (hκ : ∀ y, 0 ≤ κ y) (hκs : ∀ i, 0 ≤ κs i) (ha : 0 ≤ a) (haa : a ≤ a') (hK : K ≤ K')
    (h : Solv G Y P Leaf p κ κs R a K) : Solv G Y P Leaf p κ κs R a' K' := by
  intro u hu
  obtain ⟨D, hD, ⟨E, h1, h2, h3, h4⟩, h5⟩ := h u hu
  exact ⟨D, hD, ⟨E, h1, h2, fun i => (h3 i).trans (mul_le_mul_of_nonneg_right hK (hκs i)), h4⟩, h5.trans (Psi_mono hp hκ hu ha haa (Subset.refl _))⟩

lemma Solv.bare (h : Solv G Y P Leaf p κ (fun _ => 0) R a K) : Solv G Y P Leaf p κ κs R a 0 := by
  intro u hu
  obtain ⟨D, hD, ⟨E, h1, h2, h3, h4⟩, h5⟩ := h u hu
  exact ⟨D, hD, ⟨E, h1, h2, fun i => (h3 i).trans (by simp), h4⟩, h5⟩

lemma Solv.leaf (hp : ∀ x y, 0 ≤ p x y) (hκ : ∀ y, 0 ≤ κ y) (hκs : ∀ i, 0 ≤ κs i) (ha : 0 ≤ a) (hK : 0 ≤ K) (h : Leaf R) :
    Solv G Y P Leaf p κ κs R a K := by
  intro u hu
  refine ⟨∅, empty_subset _, ⟨∅, empty_subset _, disjoint_empty_left _, fun i => by simpa using mul_nonneg hK (hκs i), disjoint_empty_left _, by simpa using Split.done R h⟩, ?_⟩
  have h1 : Phi p u ∅ = 0 := by simp [Phi, T]
  rw [h1]; unfold Psi
  have := sum_nonneg (s := R) fun y _ => add_nonneg (hu y) (hκ y)
  have := T_nonneg (s := sy p) (X := R) (Y := R) fun x y => add_nonneg (hp x y) (hp y x)
  positivity

set_option maxHeartbeats 1600000 in
theorem cut_step (hp : ∀ x y, 0 ≤ p x y) (hκ : ∀ y, 0 ≤ κ y) {κi : I → ℝ} (hκi : ∀ i, 0 < κi i)
    (hpp : ∀ L : Finset V, (∀ i, ((Y i ∩ L).card : ℝ) ≤ κi i) → T p L L ≤ ∑ y ∈ L, κ y)
    {ty : Bool} {b₁ : ℕ} {Ms : I → ℝ} {θs : ℝ} (hκs : ∀ i, 0 ≤ κs i) (hnum : ∀ z ∈ A₀, (∀ i, 0 < κs i) ∧ θs + ∑ i, Ms i / κs i < b₁)
    (hleaf : ∀ W : Finset V, (∀ i, ((Y i ∩ W).card : ℝ) ≤ Ms i) → ((P ∩ W).card : ℝ) ≤ θs → Leaf W)
    (hset : Settled G Y P A₀ ty b₁ Ms θs R)
    {t : Bool} (hU : Fam G t R U) {lo hi n : ℕ} {Mb : I → ℝ} {O s J J' lam τ a₁ a₂ A : ℝ} (hJ : 0 < J) (hJ' : J ≤ J' ∨ (A₀ = ∅ ∧ 0 ≤ J'))
    (hball : ∀ i, ((Y i ∩ U hi).card : ℝ) ≤ Mb i) (hO : (((P \ A₀) ∩ U hi).card : ℝ) ≤ O)
    (hs : ((P ∩ U hi).card : ℝ) ≤ s) (hwin : (lo : ℝ) + n + O + s / J + ∑ i, Mb i / κi i ≤ hi)
    (hlam : 0 ≤ lam) (hτ : 0 < τ) (hpow : 1 + τ < τ * (1 + lam)^n)
    (ha1 : 0 ≤ a₁) (ha2 : 0 ≤ a₂) (hA1 : a₁ + lam + lam * τ ≤ A) (hA2 : a₂ + lam * τ ≤ A)
    (hsub : ∀ r, lo < r → r ≤ hi → ∀ X ⊆ R, ∃ K₁ K₂, Solv G Y P Leaf p κ κs (X ∩ U (r-1)) a₁ K₁ ∧
      Solv G Y P Leaf p κ κs (X \ U r) a₂ K₂ ∧ K₁ + K₂ + J' ≤ K) :
    Solv G Y P Leaf p κ κs R A K := by
  intro u hu
  have hsy : ∀ x y, 0 ≤ sy p x y := fun x y => add_nonneg (hp _ _) (hp _ _)
  have hlt : 0 ≤ lam * τ := by positivity
  have hA0 : 0 ≤ A := by linarith
  set w : V → ℝ := fun y => (u y + κ y) + A * ∑ v ∈ R, sy p v y with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => add_nonneg (add_nonneg (hu y) (hκ y)) (mul_nonneg hA0 (sum_nonneg fun v _ => hsy _ _))
  have hwS : ∀ X : Finset V, ∑ y ∈ X, w y = ∑ y ∈ X, (u y + κ y) + A * T (sy p) R X := by
    intro X; rw [hw, sum_add_distrib, ← mul_sum, ← T_swap]
  set I0 := Ioc lo hi with hI0
  set b1 := I0.filter (fun r => ¬ Disjoint (lv U r) (P \ A₀)) with hb1
  set b2 := I0.filter (fun r => J < ((P ∩ lv U r).card : ℝ)) with hb2
  set b3 : I → Finset ℕ := fun i => I0.filter (fun r => κi i < ((Y i ∩ lv U r).card : ℝ)) with hb3
  set I1 := I0 \ (b1 ∪ b2 ∪ univ.biUnion b3) with hI
  have c1 : (b1.card : ℝ) * 1 ≤ O := by
    refine le_trans (count_lv hU (P \ A₀) (m := hi) fun r hr => ?_) hO
    obtain ⟨hr, hd⟩ := mem_filter.mp hr
    have hr' := mem_Ioc.mp hr
    refine ⟨by omega, hr'.2, ?_⟩
    rw [not_disjoint_iff] at hd
    obtain ⟨v, hv, hvP⟩ := hd
    have : 0 < ((P \ A₀) ∩ lv U r).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvP, hv⟩⟩
    exact_mod_cast this
  have c2 : (b2.card : ℝ) * J ≤ s := by
    refine le_trans (count_lv hU P (m := hi) fun r hr => ?_) hs
    obtain ⟨hr, hd⟩ := mem_filter.mp hr
    have hr' := mem_Ioc.mp hr
    exact ⟨by omega, hr'.2, hd.le⟩
  have c3 : ∀ i, ((b3 i).card : ℝ) ≤ Mb i / κi i := by
    intro i
    rw [le_div_iff₀ (hκi i)]
    refine le_trans (count_lv hU (Y i) (m := hi) fun r hr => ?_) (hball i)
    obtain ⟨hr, hd⟩ := mem_filter.mp hr
    have hr' := mem_Ioc.mp hr
    exact ⟨by omega, hr'.2, hd.le⟩
  have c2' : (b2.card : ℝ) ≤ s / J := by rw [le_div_iff₀ hJ]; exact c2
  have c3' := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => c3 i
  have c4 : ((hi - lo : ℕ) : ℝ) ≤ I1.card + (b1.card + b2.card + ∑ i, ((b3 i).card : ℝ)) := by
    have h1 : I0.card ≤ I1.card + (b1 ∪ b2 ∪ univ.biUnion b3).card := by
      rw [hI]; have := card_le_card (show I0 ⊆ (I0 \ (b1 ∪ b2 ∪ univ.biUnion b3)) ∪ (b1 ∪ b2 ∪ univ.biUnion b3) by
        intro v hv; by_cases h : v ∈ b1 ∪ b2 ∪ univ.biUnion b3
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, h⟩))
      exact this.trans (card_union_le _ _)
    have h2 : (b1 ∪ b2 ∪ univ.biUnion b3).card ≤ b1.card + b2.card + ∑ i, (b3 i).card :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le)
    have h3 : I0.card = hi - lo := by simp [hI0]
    rw [h3] at h1; exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  have hcardI : n ≤ I1.card := by
    have h1 : ((hi : ℝ) - lo) ≤ ((hi - lo : ℕ) : ℝ) := by
      rcases le_total lo hi with h | h
      · rw [Nat.cast_sub h]
      · have : (hi:ℝ) ≤ lo := by exact_mod_cast h
        have h0 : (0:ℝ) ≤ ((hi - lo : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    have : (n : ℝ) ≤ I1.card := by linarith
    exact_mod_cast this
  obtain ⟨r, hrI, hgrow⟩ := growth (w := w) hw0 (B := U) hU.mono (R := R) hU.sub
    (I := I1) (by simp [hI, hI0]) hcardI hlam hτ hpow
  rw [hI, mem_sdiff] at hrI
  obtain ⟨hr0, hrb⟩ := hrI
  have hr0' := mem_Ioc.mp hr0
  have g1 : Disjoint (lv U r) (P \ A₀) := by
    by_contra h; exact hrb (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr0, h⟩)))
  have g2 : ((P ∩ lv U r).card : ℝ) ≤ J' := by
    rcases hJ' with hJ' | ⟨hA, hJ'⟩
    · refine le_trans ?_ hJ'
      by_contra h; exact hrb (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr0, not_le.mp h⟩)))
    · rw [hA, sdiff_empty] at g1
      rw [disjoint_iff_inter_eq_empty.mp g1.symm]; simpa using hJ'
  have g3 : ∀ i, ((Y i ∩ lv U r).card : ℝ) ≤ κi i := by
    intro i; by_contra h; exact hrb (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hr0, not_le.mp h⟩⟩))
  have hr1 : 1 ≤ r := by omega
  obtain ⟨UU, Λ, hUU, hΛ, hΛP, hΛc, hin, hsp⟩ := repair (R := R) hκs hnum hleaf (P ∩ lv U r) (by
    intro v hv; obtain ⟨h1, h2⟩ := mem_inter.mp hv
    refine mem_inter.mpr ⟨h1, ?_⟩; by_contra h; exact disjoint_left.mp g1 h2 (mem_sdiff.mpr ⟨h1, h⟩)) hset
  set X := R \ (UU ∪ Λ) with hX
  have hXR : X ⊆ R := sdiff_subset
  obtain ⟨K₁, K₂, hS1, hS2, hKK⟩ := hsub r hr0'.1 hr0'.2 X hXR
  set Br := U (r-1) with hBr
  set L := X ∩ lv U r with hL
  have hlevB : Disjoint (lv U r) Br := sdiff_disjoint
  have hBrr : Br ⊆ U r := hU.le (by omega)
  have hlevb : lv U r ⊆ U r := sdiff_subset
  have hLP : Disjoint L P := by
    rw [disjoint_left]; intro v hv hvP
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    have := hin v (mem_inter.mpr ⟨hvP, h2⟩) (hXR h1)
    exact (mem_sdiff.mp h1).2 (mem_union_left _ this)
  have hwL : ∑ y ∈ L, w y ≤ ∑ y ∈ lv U r, w y := sum_le_sum_of_subset_of_nonneg inter_subset_right fun y _ _ => hw0 y
  have hcomb := combine (p := p) (κ := κ) (A := A) (a₁ := a₁) (a₂ := a₂) (lam := lam) (δ := lam * τ) (u := u) (R := R) (B := Br)
    (Q := X ∩ Br) (L := L) (R₂ := X \ U r)
    (P₁ := fun D => ∃ E ⊆ X ∩ Br, Disjoint E P ∧ (∀ i, ((Y i ∩ E).card : ℝ) ≤ K₁ * κs i) ∧ Disjoint D P ∧ Split G Leaf (X ∩ Br) (D ∪ E))
    (P₂ := fun D => ∃ E ⊆ X \ U r, Disjoint E P ∧ (∀ i, ((Y i ∩ E).card : ℝ) ≤ K₂ * κs i) ∧ Disjoint D P ∧ Split G Leaf (X \ U r) (D ∪ E))
    hp hκ hu (hU.sub _) inter_subset_right (inter_subset_left.trans hXR) (sdiff_subset.trans hXR)
    (disjoint_of_subset_left inter_subset_right hlevB) (sdiff_disjoint.mono_right hBrr)
    ((sdiff_disjoint.mono_right (inter_subset_right.trans hlevb)).symm)
    (hpp L fun i => le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left inter_subset_right)) (g3 i)) ha1 ha2 hlam hlt (by linarith) (by linarith)
    (by
      rw [← hwS, ← hwS, ← hwS]
      have : lam * (∑ y ∈ Br, w y + τ * ∑ y ∈ R, w y) = lam * ∑ y ∈ Br, w y + lam * τ * ∑ y ∈ R, w y := by ring
      rw [← this]; exact hwL.trans hgrow)
    (fun u hu => by obtain ⟨D, a, b, c⟩ := hS1 u hu; exact ⟨D, a, b, c⟩)
    (fun u hu => by obtain ⟨D, a, b, c⟩ := hS2 u hu; exact ⟨D, a, b, c⟩)
  obtain ⟨D₁, D₂, hD1, hD2, ⟨E₁, e1, e2, e3, e4, e5⟩, ⟨E₂, f1, f2, f3, f4, f5⟩, hcost⟩ := hcomb
  have hLR : L ⊆ R := inter_subset_left.trans hXR
  refine ⟨L ∪ D₁ ∪ D₂, union_subset (union_subset hLR (hD1.trans (inter_subset_left.trans hXR))) (hD2.trans (sdiff_subset.trans hXR)),
    ⟨Λ ∪ E₁ ∪ E₂, union_subset (union_subset hΛ (e1.trans (inter_subset_left.trans hXR))) (f1.trans (sdiff_subset.trans hXR)), ?_, ?_, ?_, ?_⟩, hcost⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hΛP, e2⟩, f2⟩
  · intro i
    have h1 : ((Y i ∩ (Λ ∪ E₁ ∪ E₂)).card : ℝ) ≤ (Y i ∩ Λ).card + (Y i ∩ E₁).card + (Y i ∩ E₂).card := by
      rw [inter_union_distrib_left, inter_union_distrib_left]
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h2 := mul_le_mul_of_nonneg_right g2 (hκs i)
    have h3 := mul_le_mul_of_nonneg_right hKK (hκs i)
    linarith [hΛc i, e3 i, f3 i]
  · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hLP, e4⟩, f4⟩
  · have hcut := Split.cut (G := G) (Leaf := Leaf) t (X ∩ Br) L (X \ U r) (D₁ ∪ E₁) (D₂ ∪ E₂)
      ((disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hlevB.symm)))
      ((sdiff_disjoint.mono_right (inter_subset_right.trans hBrr)).symm) ((sdiff_disjoint.mono_right (inter_subset_right.trans hlevb)).symm)
      (by
        intro u hu y hy ha
        have := hU.step _ u (mem_inter.mp hu).2 y (hXR (mem_sdiff.mp hy).1) ha
        rw [Nat.sub_add_cancel hr1] at this
        exact (mem_sdiff.mp hy).2 this) e5 f5
    have eX : X ∩ Br ∪ L ∪ X \ U r = X := by
      ext v
      have : v ∈ Br → v ∈ U r := fun h => hBrr h
      simp only [hL, lv, mem_union, mem_inter, mem_sdiff]; tauto
    rw [eX] at hcut
    have := hsp _ hcut
    have e : Λ ∪ (L ∪ (D₁ ∪ E₁) ∪ (D₂ ∪ E₂)) = L ∪ D₁ ∪ D₂ ∪ (Λ ∪ E₁ ∪ E₂) := by
      ext v; simp only [mem_union]; tauto
    rwa [e] at this

end Decomp
