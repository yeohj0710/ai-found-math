import DirectedDecomposition.LevelCut

/-! Solving a region inside a ball (section 5, Lemma 3). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V] {I : Type*} [Fintype I]

/-- any two vertices of `S` are joined in the whole digraph by walks of length at most `g`, in both directions -/
def Tight (G : V → V → Prop) (g : ℕ) (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, ∃ n ≤ g, Walk G n u v

/-- data of one step for one colour: `Y i` are the sets that are counted, `P` the protected set, `t` the type of the region -/
structure Dat (V I : Type*) where
  (G : V → V → Prop) (Y : I → Finset V) (P A₀ : Finset V) (t : Bool) (p : V → V → ℝ) (κ : V → ℝ)
  (g b₁ rs ω n b' : ℕ)
  (Ms κs κi Mb M' : I → ℝ) (θs J O s θ' lam τ Tν : ℝ)

namespace Dat
variable (d : Dat V I)
noncomputable def nu (X : Finset V) : ℝ := ∑ i, ((d.Y i ∩ X).card : ℝ) / d.M' i + ((d.P ∩ X).card : ℝ) / d.θ'
def Small (X : Finset V) : Prop := (∀ i, ((d.Y i ∩ X).card : ℝ) ≤ d.M' i) ∧ ((d.P ∩ X).card : ℝ) ≤ d.θ'
/-- leaves have one type -/
def Leaf (S : Finset V) : Prop := Tight d.G d.g S ∨ ∃ t, ∀ v ∈ S, d.Small (ball d.G t S v d.b')

structure Ok : Prop where
  hp : ∀ x y, 0 ≤ d.p x y
  hκ : ∀ y, 0 ≤ d.κ y
  hκi : ∀ i, 0 < d.κi i
  hpp : ∀ L : Finset V, (∀ i, ((d.Y i ∩ L).card : ℝ) ≤ d.κi i) → T d.p L L ≤ ∑ y ∈ L, d.κ y
  hκs : ∀ i, 0 ≤ d.κs i
  hnum : ∀ z ∈ d.A₀, (∀ i, 0 < d.κs i) ∧ d.θs + ∑ i, d.Ms i / d.κs i < d.b₁
  hMs : ∀ i, d.Ms i ≤ d.M' i
  hθs : d.θs ≤ d.θ'
  hM' : ∀ i, 0 < d.M' i
  hθ' : 0 < d.θ'
  hb1 : d.b' + d.ω ≤ d.b₁
  hb2 : d.b' + d.ω ≤ d.rs
  hJ : 0 < d.J
  hlam : 0 ≤ d.lam
  hτ : 0 < d.τ
  hpow : 1 + d.τ < d.τ * (1 + d.lam)^d.n
  hω : (d.n : ℝ) + d.O + d.s / d.J + ∑ i, d.Mb i / d.κi i ≤ d.ω
  hrad : 4 * d.rs + 6 * d.ω + 1 < d.g

variable {d}
lemma nu_nonneg (h : d.Ok) (X : Finset V) : 0 ≤ d.nu X :=
  add_nonneg (sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (h.hM' i).le) (div_nonneg (Nat.cast_nonneg _) h.hθ'.le)

lemma nu_mono (h : d.Ok) {X Z : Finset V} (hXZ : X ⊆ Z) : d.nu X ≤ d.nu Z := by
  unfold nu
  have h2 : ∀ S : Finset V, ((S ∩ X).card : ℝ) ≤ (S ∩ Z).card := fun S => by exact_mod_cast card_le_card (inter_subset_inter_left hXZ)
  exact add_le_add (sum_le_sum fun i _ => div_le_div_of_nonneg_right (h2 _) (h.hM' i).le) (div_le_div_of_nonneg_right (h2 _) h.hθ'.le)

lemma nu_union {X Z : Finset V} (hXZ : Disjoint X Z) : d.nu (X ∪ Z) = d.nu X + d.nu Z := by
  have h2 : ∀ S : Finset V, ((S ∩ (X ∪ Z)).card : ℝ) = (S ∩ X).card + (S ∩ Z).card := fun S => by
    rw [inter_union_distrib_left, card_union_of_disjoint (hXZ.mono inter_subset_right inter_subset_right)]; push_cast; rfl
  unfold nu
  simp only [h2, add_div, sum_add_distrib]; ring

lemma nu_add (h : d.Ok) {X Y Z : Finset V} (hXY : Disjoint X Y) (hX : X ⊆ Z) (hY : Y ⊆ Z) : d.nu X + d.nu Y ≤ d.nu Z := by
  rw [← nu_union hXY]; exact nu_mono h (union_subset hX hY)

lemma small_of_nu (h : d.Ok) {X : Finset V} (hX : d.nu X ≤ 1) : d.Small X := by
  have h1 : ∀ i, 0 ≤ ((d.Y i ∩ X).card : ℝ) / d.M' i := fun i => div_nonneg (Nat.cast_nonneg _) (h.hM' i).le
  have h2 : 0 ≤ ((d.P ∩ X).card : ℝ) / d.θ' := div_nonneg (Nat.cast_nonneg _) h.hθ'.le
  unfold nu at hX
  constructor
  · intro i
    have h3 := single_le_sum (f := fun i => ((d.Y i ∩ X).card : ℝ) / d.M' i) (fun i _ => h1 i) (mem_univ i)
    have : ((d.Y i ∩ X).card : ℝ) / d.M' i ≤ 1 := by linarith
    rwa [div_le_one (h.hM' i)] at this
  · have : ((d.P ∩ X).card : ℝ) / d.θ' ≤ 1 := by linarith [sum_nonneg fun i (_ : i ∈ (univ : Finset I)) => h1 i]
    rwa [div_le_one h.hθ'] at this

lemma Small.mono {X Z : Finset V} (h : d.Small Z) (hXZ : X ⊆ Z) : d.Small X :=
  ⟨fun i => le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hXZ)) (h.1 i), le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hXZ)) h.2⟩

lemma leaf_of_small {W : Finset V} (h : d.Small W) : d.Leaf W := Or.inr ⟨true, fun v _ => h.mono ball_sub⟩

lemma hleaf (h : d.Ok) : ∀ W : Finset V, (∀ i, ((d.Y i ∩ W).card : ℝ) ≤ d.Ms i) → ((d.P ∩ W).card : ℝ) ≤ d.θs → d.Leaf W :=
  fun W h1 h2 => leaf_of_small ⟨fun i => (h1 i).trans (h.hMs i), h2.trans h.hθs⟩

/-- what we need to know of a region inside a cell -/
structure Reg (d : Dat V I) (R : Finset V) : Prop where
  c1 : ∀ i, ((d.Y i ∩ R).card : ℝ) ≤ d.Mb i
  c2 : ((d.P ∩ R).card : ℝ) ≤ d.s
  c3 : (((d.P \ d.A₀) ∩ R).card : ℝ) ≤ d.O
  c4 : Settled d.G d.Y d.P d.A₀ d.t d.b₁ d.Ms d.θs R
  c5 : d.nu R ≤ d.Tν

lemma Reg.mono (h : d.Ok) {R S : Finset V} (hR : Reg d R) (hS : S ⊆ R) : Reg d S :=
  ⟨fun i => le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hS)) (hR.c1 i), le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hS)) hR.c2,
   le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hS)) hR.c3, hR.c4.mono hS, (nu_mono h hS).trans hR.c5⟩

abbrev Sol (d : Dat V I) (R : Finset V) (a K : ℝ) : Prop := Solv d.G d.Y d.P d.Leaf d.p d.κ d.κs R a K

/-- cut_step for a region and any level family -/
lemma cut (h : d.Ok) {R : Finset V} (hR : Reg d R) {t : Bool} {U : ℕ → Finset V} (hU : Fam d.G t R U) {lo hi : ℕ} (hhi : lo + d.ω ≤ hi) {a₁ a₂ A K : ℝ}
    (ha1 : 0 ≤ a₁) (ha2 : 0 ≤ a₂) (hA1 : a₁ + d.lam + d.lam * d.τ ≤ A) (hA2 : a₂ + d.lam * d.τ ≤ A)
    (hsub : ∀ r, lo < r → r ≤ hi → ∀ X ⊆ R, ∃ K₁ K₂, d.Sol (X ∩ U (r-1)) a₁ K₁ ∧
      d.Sol (X \ U r) a₂ K₂ ∧ K₁ + K₂ + d.J ≤ K) : d.Sol R A K := by
  have hb : U hi ⊆ R := hU.sub _
  refine cut_step (Mb := d.Mb) (O := d.O) (s := d.s) (n := d.n) (lam := d.lam) (τ := d.τ) h.hp h.hκ h.hκi h.hpp h.hκs h.hnum (hleaf h) hR.c4 hU h.hJ (Or.inl (le_refl d.J))
    (hR.mono h hb).c1 (hR.mono h hb).c3 (hR.mono h hb).c2 ?_ h.hlam h.hτ h.hpow ha1 ha2 hA1 hA2 hsub
  have : ((lo + d.ω : ℕ) : ℝ) ≤ hi := by exact_mod_cast hhi
  push_cast at this; linarith [h.hω]

def Good (d : Dat V I) (R : Finset V) (x : V) : Prop := x ∈ d.A₀ ∨ ∃ t, d.nu (ball d.G t R x d.rs) ≤ 1

noncomputable def δ (d : Dat V I) : ℝ := d.lam * d.τ
noncomputable def co (d : Dat V I) (h : ℕ) : ℝ := (d.lam + d.δ) + h * (3 * (d.lam + d.δ) + 2 * (d.δ * d.Tν))

lemma ball_pre {G : V → V → Prop} {t : Bool} {R : Finset V} {x y : V} (hx : x ∈ R) (hy : y ∈ R) (ha : adj G t x y) (n : ℕ) :
    ball G t R y n ⊆ ball G t R x (n+1) := by
  induction n with
  | zero =>
    intro v hv
    simp only [ball, mem_filter] at hv
    rw [hv.2]; exact step_mem (n := 0) (by simp [ball, hx]) hy ha
  | succ n ih =>
    intro v hv
    simp only [ball, mem_union, mem_filter] at hv
    rcases hv with hv | ⟨hv, u, hu, hau⟩
    · exact ball_mono (Nat.le_succ _) (ih hv)
    · exact step_mem (ih hu) hv hau

/-- a region in which every vertex has a small ball in one of the two directions is one cut away from leaves of one type -/
lemma leaf_of_good (h : d.Ok) {R : Finset V} (hR : Reg d R) (hall : ∀ x ∈ R, Good d R x) {K : ℝ} (hK : d.J ≤ K) : d.Sol R (d.lam + d.δ) K := by
  set ρ := d.b' + d.ω with hρ
  have hgood : ∀ v ∈ R, ∃ t, d.Small (ball d.G t R v ρ) := by
    intro v hv
    rcases hall v hv with hA | ⟨t, ht⟩
    · obtain ⟨h1, h2⟩ := hR.c4 v hv hA
      exact ⟨d.t, Small.mono ⟨fun i => (h1 i).trans (h.hMs i), h2.trans h.hθs⟩ (ball_mono h.hb1)⟩
    · exact ⟨t, (small_of_nu h ht).mono (ball_mono h.hb2)⟩
  have hδ : 0 ≤ d.δ := mul_nonneg h.hlam h.hτ.le
  set U : ℕ → Finset V := fun m => R.filter fun v => ρ ≤ m ∨ d.Small (ball d.G true R v (ρ - m)) with hU
  have hF : Fam d.G true R U := by
    refine ⟨fun m => ?_, fun m => filter_subset _ _, fun m u hu y hy ha => ?_⟩
    · intro v hv; obtain ⟨h1, h2⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (h2.mono (ball_mono (by omega)))
    · obtain ⟨h1, h2⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨hy, ?_⟩
      by_cases hm : ρ ≤ m
      · exact Or.inl (by omega)
      · rcases h2 with h2 | h2
        · exact absurd h2 hm
        · refine Or.inr (h2.mono ?_)
          have := ball_pre h1 hy ha (ρ - (m+1))
          rwa [show ρ - (m+1) + 1 = ρ - m by omega] at this
  refine cut h hR hF (lo := 0) (hi := d.ω) (by omega) (a₁ := 0) (a₂ := 0) (le_refl _) (le_refl _) (by unfold δ; linarith) (by unfold δ; linarith [h.hlam]) ?_
  intro r hr1 hr2 X hX
  refine ⟨0, 0, Solv.leaf h.hp h.hκ h.hκs (le_refl _) (le_refl _) (Or.inr ⟨true, fun v hv => ?_⟩),
    Solv.leaf h.hp h.hκ h.hκs (le_refl _) (le_refl _) (Or.inr ⟨false, fun v hv => ?_⟩), by linarith⟩
  · have := ((mem_filter.mp (mem_inter.mp hv).2).2).resolve_left (by omega)
    exact this.mono ((ball_mono (by omega)).trans (ball_region_mono (inter_subset_left.trans hX)))
  · obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    obtain ⟨t, ht⟩ := hgood v (hX h1)
    cases t with
    | true => exact absurd (mem_filter.mpr ⟨hX h1, Or.inr (ht.mono (ball_mono (by omega)))⟩) h2
    | false => exact ht.mono ((ball_mono (by omega)).trans (ball_region_mono (sdiff_subset.trans hX)))
def Node (d : Dat V I) (h : ℕ) : Prop := ∀ R, Reg d R → d.nu R ≤ 2^h → d.Sol R (d.co h) (4 * h * d.J * d.nu R)

lemma δ_nonneg (h : d.Ok) : 0 ≤ d.δ := mul_nonneg h.hlam h.hτ.le

lemma co_nonneg (h : d.Ok) (hT : 0 ≤ d.Tν) (k : ℕ) : 0 ≤ d.co k := by
  have := δ_nonneg h; have := h.hlam; have := h.hτ; unfold co; positivity

lemma acyc_core (h : d.Ok) {R Q S : Finset V} {x₀ x₁ m : V} {r₁ r₂ : ℕ} (hr1 : r₁ ≤ d.rs + 2 * d.ω) (hr2 : r₂ ≤ d.rs + 2 * d.ω)
    (hQ : Q ⊆ ball d.G true R x₀ r₁) (hS : S ⊆ ball d.G false Q x₁ r₂)
    (hm1 : m ∈ ball d.G true R x₁ (d.rs + d.ω)) (hm2 : m ∈ ball d.G false R x₀ (d.rs + d.ω)) : Tight d.G d.g S := by
  intro u hu v hv
  obtain ⟨k1, l1, w1⟩ := walk_of_ball_false (hS hu)
  obtain ⟨k2, l2, w2⟩ := walk_of_ball_true hm1
  obtain ⟨k3, l3, w3⟩ := walk_of_ball_false hm2
  obtain ⟨k4, l4, w4⟩ := walk_of_ball_true (hQ (ball_sub (hS hv)))
  have := h.hrad
  exact ⟨_, by omega, w1.trans (w2.trans (w3.trans w4))⟩

lemma meet (h : d.Ok) {R X Y : Finset V} {N : ℝ} (hX : X ⊆ R) (hY : Y ⊆ R) (hN : d.nu R ≤ N) (h1 : N / 2 < d.nu X) (h2 : N / 2 < d.nu Y) :
    ∃ m, m ∈ X ∧ m ∈ Y := by
  by_contra hcon
  have : Disjoint X Y := by rw [disjoint_left]; intro v a b; exact hcon ⟨v, a, b⟩
  have := nu_add h this hX hY; linarith

/-- light vertex: common part of both carving loops -/
lemma carve (h : d.Ok) {R : Finset V} (hR : Reg d R) {k : ℕ} (hnode : Node d k) (hT : 0 ≤ d.Tν) {x : V} (hx : x ∈ R) {t : Bool}
    (hbad : 1 < d.nu (ball d.G t R x d.rs)) (hlight : d.nu (ball d.G t R x (d.rs + d.ω)) ≤ 2^k)
    {c m : ℝ} (hc : d.co k + d.lam + d.δ ≤ c) (hm : 4 * (k:ℝ) + 1 ≤ m)
    (hrest : ∀ S ⊆ R, S.card < R.card → d.Sol S (c + d.δ * d.nu S) (m * d.J * d.nu S)) :
    d.Sol R (c + d.δ * d.nu R) (m * d.J * d.nu R) := by
  have hδ := δ_nonneg h
  have hκ := h.hJ.le
  have hco := co_nonneg h hT k
  have hl := h.hlam
  have hν := nu_nonneg h R
  have hR1 : 1 ≤ d.nu R := hbad.le.trans (nu_mono h ball_sub)
  have hδν : 0 ≤ d.δ * d.nu R := mul_nonneg hδ hν
  refine cut h hR (Fam.ball x : Fam d.G t R _) (lo := d.rs) (hi := d.rs + d.ω) (le_refl _) (a₁ := d.co k) (a₂ := c + d.δ * (d.nu R - 1)) hco
    (by nlinarith) (by unfold δ at *; linarith) (by unfold δ at *; linarith) ?_
  intro r hr1 hr2 X hX
  have hsub1 : ball d.G t R x (r-1) ⊆ ball d.G t R x (d.rs + d.ω) := ball_mono (by omega)
  have hU : 1 < d.nu (ball d.G t R x (r-1)) := hbad.trans_le (nu_mono h (ball_mono (by omega)))
  have hQ : d.nu (X ∩ ball d.G t R x (r-1)) ≤ d.nu (ball d.G t R x (r-1)) := nu_mono h inter_subset_right
  have hS : X \ ball d.G t R x r ⊆ R := sdiff_subset.trans hX
  have hadd : d.nu (ball d.G t R x (r-1)) + d.nu (X \ ball d.G t R x r) ≤ d.nu R :=
    nu_add h ((sdiff_disjoint.mono_right (ball_mono (by omega))).symm) ball_sub hS
  have hcard : (X \ ball d.G t R x r).card < R.card := card_lt_card ⟨hS, fun hh => (mem_sdiff.mp (hh hx)).2 (self_mem hx)⟩
  refine ⟨_, _, hnode _ (hR.mono h (inter_subset_left.trans hX)) (hQ.trans ((nu_mono h hsub1).trans hlight)),
    (hrest _ hS hcard).mono h.hp h.hκ h.hκs ?_ ?_ (le_refl _), ?_⟩
  · have := nu_nonneg h (X \ ball d.G t R x r); nlinarith
  · have := mul_le_mul_of_nonneg_left (show d.nu (X \ ball d.G t R x r) ≤ d.nu R - 1 by linarith) hδ
    linarith
  · have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    set q := d.nu (X ∩ ball d.G t R x (r-1))
    set b := d.nu (ball d.G t R x (r-1))
    set v := d.nu (X \ ball d.G t R x r)
    have i1 : 4 * (k:ℝ) * q + m * v + 1 ≤ m * d.nu R := by
      have j1 : 4 * (k:ℝ) * q ≤ 4 * k * b := mul_le_mul_of_nonneg_left hQ (by positivity)
      have j2 : (4 * (k:ℝ) + 1) * b ≤ m * b := mul_le_mul_of_nonneg_right hm (by linarith)
      have j3 : m * (b + v) ≤ m * d.nu R := mul_le_mul_of_nonneg_left hadd (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right i1 hκ
    linarith

lemma leaf_case (h : d.Ok) {R : Finset V} (hR : Reg d R) (hall : ∀ x ∈ R, Good d R x) {A m : ℝ} (hA : d.lam + d.δ ≤ A) (hm : 1 ≤ m) :
    d.Sol R A (m * d.J * d.nu R) := by
  have hν := nu_nonneg h R
  have hJ := h.hJ.le
  have hδ := δ_nonneg h
  have hl := h.hlam
  by_cases h1 : d.nu R ≤ 1
  · exact Solv.leaf h.hp h.hκ h.hκs (by linarith) (by positivity) (leaf_of_small (small_of_nu h h1))
  · refine (leaf_of_good h hR hall (K := m * d.J * d.nu R) ?_).mono h.hp h.hκ h.hκs (by positivity) hA (le_refl _)
    have h2 : 1 ≤ m * d.nu R := by nlinarith
    nlinarith

lemma co_ge (h : d.Ok) (hT : 0 ≤ d.Tν) (k : ℕ) : d.lam + d.δ ≤ d.co k := by
  have := δ_nonneg h; have := h.hlam; have := h.hτ; unfold co
  have : 0 ≤ (k:ℝ) * (3 * (d.lam + d.δ) + 2 * (d.δ * d.Tν)) := by positivity
  linarith

lemma dichotomy (h : d.Ok) {R : Finset V} (hR : Reg d R) (k : ℕ) :
    (∀ x ∈ R, Good d R x) ∨ (∃ x ∈ R, ∃ t, 1 < d.nu (ball d.G t R x d.rs) ∧ d.nu (ball d.G t R x (d.rs + d.ω)) ≤ 2^k) ∨
      ∃ x ∈ R, ∀ t, 1 < d.nu (ball d.G t R x d.rs) ∧ 2^k < d.nu (ball d.G t R x (d.rs + d.ω)) := by
  by_cases hall : ∀ x ∈ R, Good d R x
  · exact Or.inl hall
  · right
    simp only [not_forall] at hall
    obtain ⟨x, hx, hg⟩ := hall
    have hb : ∀ t, 1 < d.nu (ball d.G t R x d.rs) := by
      intro t; by_contra hh; exact hg (Or.inr ⟨t, not_lt.mp hh⟩)
    by_cases hl : ∃ t, d.nu (ball d.G t R x (d.rs + d.ω)) ≤ 2^k
    · obtain ⟨t, ht⟩ := hl; exact Or.inl ⟨x, hx, t, hb t, ht⟩
    · exact Or.inr ⟨x, hx, fun t => ⟨hb t, by by_contra hh; exact hl ⟨t, not_lt.mp hh⟩⟩⟩

/-- second loop, inside the out-ball of a heavy vertex x₀ -/
lemma loop2 (h : d.Ok) (hT : 0 ≤ d.Tν) {k : ℕ} (hnode : Node d k) {R₀ : Finset V} {x₀ : V} {r₁ : ℕ} (hr1 : r₁ ≤ d.rs + 2 * d.ω)
    (hR0 : d.nu R₀ ≤ 2^(k+1)) (hx0 : 2^k < d.nu (ball d.G false R₀ x₀ (d.rs + d.ω))) :
    ∀ n : ℕ, ∀ R : Finset V, R.card ≤ n → Reg d R → R ⊆ ball d.G true R₀ x₀ r₁ →
      d.Sol R (d.co k + 2 * (d.lam + d.δ) + d.δ * d.nu R) ((4 * k + 2) * d.J * d.nu R) := by
  have hδ := δ_nonneg h
  have hκ := h.hJ.le
  have hco := co_nonneg h hT k
  have hcg := co_ge h hT k
  have hl := h.hlam
  intro n
  induction n with
  | zero =>
    intro R hn hR _
    have : R = ∅ := by simpa using hn
    subst this
    have hν := nu_nonneg h (∅ : Finset V)
    refine Solv.leaf h.hp h.hκ h.hκs (by positivity) (by positivity) (Or.inr (by simp))
  | succ n ih =>
    intro R hn hR hsub
    have hν := nu_nonneg h R
    have hRR0 : R ⊆ R₀ := hsub.trans ball_sub
    rcases dichotomy h hR k with hL | ⟨x, hx, t, hb, hlight⟩ | ⟨x, hx, hheavy⟩
    · exact leaf_case h hR hL (by linarith [mul_nonneg hδ hν]) (by linarith [show (0:ℝ) ≤ k from Nat.cast_nonneg _])
    · exact carve h hR hnode hT hx hb hlight (by linarith) (by linarith) fun S hS hc => ih S (by omega) (hR.mono h hS) (hS.trans hsub)
    · obtain ⟨hb1, hh1⟩ := hheavy true
      obtain ⟨hb2, hh2⟩ := hheavy false
      have hR1 : 1 ≤ d.nu R := hb1.le.trans (nu_mono h ball_sub)
      obtain ⟨m, hm1, hm2⟩ := meet h (R := R₀) (X := ball d.G true R x (d.rs + d.ω)) (Y := ball d.G false R₀ x₀ (d.rs + d.ω)) (N := 2^(k+1))
        (ball_sub.trans hRR0) ball_sub hR0 (by rw [pow_succ]; linarith) (by rw [pow_succ]; linarith)
      have hδν : 0 ≤ d.δ * d.nu R := mul_nonneg hδ hν
      refine cut h hR (Fam.ball x : Fam d.G false R _) (lo := d.rs + d.ω) (hi := d.rs + 2 * d.ω) (by omega) (a₁ := 0) (a₂ := d.co k) (le_refl _) hco
        (by unfold δ at *; linarith) (by unfold δ at *; linarith) ?_
      intro r hr1' hr2 X hX
      have hS : X \ ball d.G false R x r ⊆ R := sdiff_subset.trans hX
      have hadd : d.nu (ball d.G false R x (d.rs + d.ω)) + d.nu (X \ ball d.G false R x r) ≤ d.nu R :=
        nu_add h ((sdiff_disjoint.mono_right (ball_mono (by omega))).symm) ball_sub hS
      have hRn := nu_mono h hRR0
      have hp2 : (2:ℝ)^(k+1) = 2 * 2^k := by rw [pow_succ]; ring
      refine ⟨0, _, Solv.leaf h.hp h.hκ h.hκs (le_refl _) (le_refl _) (Or.inl ?_), hnode _ (hR.mono h hS) (by linarith), ?_⟩
      · exact acyc_core h (R := R₀) (x₀ := x₀) (x₁ := x) (r₁ := r₁) (r₂ := r - 1) hr1 (by omega) hsub inter_subset_right
          (ball_region_mono hRR0 hm1) hm2
      · have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
        have hs0 := nu_nonneg h (X \ ball d.G false R x r)
        have i1 : 4 * (k:ℝ) * d.nu (X \ ball d.G false R x r) + 1 ≤ (4 * k + 2) * d.nu R := by
          have : 4 * (k:ℝ) * d.nu (X \ ball d.G false R x r) ≤ 4 * k * d.nu R := mul_le_mul_of_nonneg_left (nu_mono h hS) (by positivity)
          linarith
        have := mul_le_mul_of_nonneg_right i1 hκ
        linarith

lemma loop1 (h : d.Ok) (hT : 0 ≤ d.Tν) {k : ℕ} (hnode : Node d k) :
    ∀ n : ℕ, ∀ R : Finset V, R.card ≤ n → Reg d R → d.nu R ≤ 2^(k+1) →
      d.Sol R (d.co k + 3 * (d.lam + d.δ) + d.δ * d.Tν + d.δ * d.nu R) ((4 * k + 4) * d.J * d.nu R) := by
  have hδ := δ_nonneg h
  have hκ := h.hJ.le
  have hco := co_nonneg h hT k
  have hcg := co_ge h hT k
  have hl := h.hlam
  have hδT : 0 ≤ d.δ * d.Tν := mul_nonneg hδ hT
  intro n
  induction n with
  | zero =>
    intro R hn hR _
    have : R = ∅ := by simpa using hn
    subst this
    have hν := nu_nonneg h (∅ : Finset V)
    refine Solv.leaf h.hp h.hκ h.hκs (by positivity) (by positivity) (Or.inr (by simp))
  | succ n ih =>
    intro R hn hR hRk
    have hν := nu_nonneg h R
    rcases dichotomy h hR k with hL | ⟨x, hx, t, hb, hlight⟩ | ⟨x, hx, hheavy⟩
    · exact leaf_case h hR hL (by linarith [mul_nonneg hδ hν]) (by linarith [show (0:ℝ) ≤ k from Nat.cast_nonneg _])
    · exact carve h hR hnode hT hx hb hlight (by linarith) (by linarith) fun S hS hc => ih S (by omega) (hR.mono h hS) ((nu_mono h hS).trans hRk)
    · obtain ⟨hb1, hh1⟩ := hheavy true
      obtain ⟨hb2, hh2⟩ := hheavy false
      have hR1 : 1 ≤ d.nu R := hb1.le.trans (nu_mono h ball_sub)
      have hδν : 0 ≤ d.δ * d.nu R := mul_nonneg hδ hν
      refine cut h hR (Fam.ball x : Fam d.G true R _) (lo := d.rs + d.ω) (hi := d.rs + 2 * d.ω) (by omega)
        (a₁ := d.co k + 2 * (d.lam + d.δ) + d.δ * d.Tν) (a₂ := d.co k) (by positivity) hco
        (by unfold δ at *; linarith) (by unfold δ at *; linarith) ?_
      intro r hr1' hr2 X hX
      have hS : X \ ball d.G true R x r ⊆ R := sdiff_subset.trans hX
      have hQR : X ∩ ball d.G true R x (r-1) ⊆ R := inter_subset_left.trans hX
      have hadd : d.nu (ball d.G true R x (d.rs + d.ω)) + d.nu (X \ ball d.G true R x r) ≤ d.nu R :=
        nu_add h ((sdiff_disjoint.mono_right (ball_mono (by omega))).symm) ball_sub hS
      have hp2 : (2:ℝ)^(k+1) = 2 * 2^k := by rw [pow_succ]; ring
      have hadd2 : d.nu (X ∩ ball d.G true R x (r-1)) + d.nu (X \ ball d.G true R x r) ≤ d.nu R :=
        nu_add h ((sdiff_disjoint.mono_right (inter_subset_right.trans (ball_mono (by omega)))).symm) hQR hS
      have hl2 := loop2 h hT hnode (R₀ := R) (x₀ := x) (r₁ := r - 1) (by omega) hRk hh2 _ (X ∩ ball d.G true R x (r-1)) (le_refl _) (hR.mono h hQR) inter_subset_right
      refine ⟨_, _, hl2.mono h.hp h.hκ h.hκs ?_ ?_ (le_refl _), hnode _ (hR.mono h hS) (by linarith), ?_⟩
      · have := nu_nonneg h (X ∩ ball d.G true R x (r-1)); positivity
      · have := mul_le_mul_of_nonneg_left (hR.mono h hQR).c5 hδ; linarith
      · have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
        have hs0 := nu_nonneg h (X \ ball d.G true R x r)
        have i1 : (4 * (k:ℝ) + 2) * d.nu (X ∩ ball d.G true R x (r-1)) + 4 * k * d.nu (X \ ball d.G true R x r) + 1 ≤ (4 * k + 4) * d.nu R := by
          have := mul_le_mul_of_nonneg_left hadd2 (show (0:ℝ) ≤ 4 * k + 2 by positivity)
          linarith
        have := mul_le_mul_of_nonneg_right i1 hκ
        linarith

theorem node (h : d.Ok) (hT : 0 ≤ d.Tν) (k : ℕ) : Node d k := by
  induction k with
  | zero =>
    intro R hR hν
    have hν0 := nu_nonneg h R
    have hκ := h.hJ.le
    refine Solv.leaf h.hp h.hκ h.hκs (co_nonneg h hT 0) (by positivity) (leaf_of_small (small_of_nu h (by simpa using hν)))
  | succ k ih =>
    intro R hR hν
    have hδ := δ_nonneg h
    have hco := co_nonneg h hT k
    have hcg := co_ge h hT k
    have hl := h.hlam
    have hν0 := nu_nonneg h R
    refine (loop1 h hT ih _ R (le_refl _) hR hν).mono h.hp h.hκ h.hκs (by positivity) ?_ ?_
    · have := mul_le_mul_of_nonneg_left hR.c5 hδ
      unfold co; push_cast; linarith
    · push_cast; apply le_of_eq; ring
end Dat

end Decomp
