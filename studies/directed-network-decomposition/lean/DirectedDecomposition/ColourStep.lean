import DirectedDecomposition.Region

/-! One old leaf: layer cut and the two loops (section 6). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V] {I : Type*} [Fintype I]
namespace Dat
variable {d : Dat V I}

lemma cint {S X Z : Finset V} (h : X ⊆ Z) : ((S ∩ X).card : ℝ) ≤ (S ∩ Z).card := by
  exact_mod_cast card_le_card (inter_subset_inter_left h)

noncomputable def nus (d : Dat V I) (X : Finset V) : ℝ := ∑ i, ((d.Y i ∩ X).card : ℝ) / d.Ms i + ((d.P ∩ X).card : ℝ) / d.θs

/-- vertices whose old ball is crowded in some `Y i` -/
noncomputable def Cr (d : Dat V I) (β : V → Finset V) : Finset V := univ.filter fun v => ∃ i, d.Mb i < ((d.Y i ∩ β v).card : ℝ)

structure StepOk (d : Dat V I) (β : V → Finset V) (h : ℕ) : Prop where
  ok : d.Ok
  hMs0 : ∀ i, 0 < d.Ms i
  hθs0 : 0 < d.θs
  hA : ∀ v, v ∈ d.A₀ ↔ ((d.P ∩ β v).card : ℝ) ≤ d.O
  hPs : (d.P.card : ℝ) ≤ d.s
  hPO : ((d.P \ d.A₀).card : ℝ) ≤ d.O
  hν1 : d.nu univ ≤ 2^h
  hν3 : d.nu univ ≤ d.Tν
  hν4 : d.nus univ ≤ 1 / d.τ
  hν5 : d.Tν ≤ 1 / d.τ
  hτ1 : d.τ ≤ 1
  hc1 : ∀ i, ((d.Y i ∩ d.Cr β).card : ℝ) ≤ d.Mb i
  hc2 : ((d.P ∩ d.Cr β).card : ℝ) ≤ d.O

variable {β : V → Finset V} {h : ℕ}

lemma nus_mono (H : StepOk d β h) {X Z : Finset V} (hXZ : X ⊆ Z) : d.nus X ≤ d.nus Z := by
  unfold nus
  have h2 : ∀ S : Finset V, ((S ∩ X).card : ℝ) ≤ (S ∩ Z).card := fun S => by exact_mod_cast card_le_card (inter_subset_inter_left hXZ)
  exact add_le_add (sum_le_sum fun i _ => div_le_div_of_nonneg_right (h2 _) (H.hMs0 i).le) (div_le_div_of_nonneg_right (h2 _) H.hθs0.le)

lemma nus_add (H : StepOk d β h) {X Z W : Finset V} (hXZ : Disjoint X Z) (hX : X ⊆ W) (hZ : Z ⊆ W) : d.nus X + d.nus Z ≤ d.nus W := by
  have h2 : ∀ S : Finset V, ((S ∩ (X ∪ Z)).card : ℝ) = (S ∩ X).card + (S ∩ Z).card := fun S => by
    rw [inter_union_distrib_left, card_union_of_disjoint (hXZ.mono inter_subset_right inter_subset_right)]; push_cast; rfl
  have : d.nus (X ∪ Z) = d.nus X + d.nus Z := by
    unfold nus; simp only [h2, add_div, sum_add_distrib]; ring
  rw [← this]; exact nus_mono H (union_subset hX hZ)

lemma nus_nonneg (H : StepOk d β h) (X : Finset V) : 0 ≤ d.nus X :=
  add_nonneg (sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (H.hMs0 i).le) (div_nonneg (Nat.cast_nonneg _) H.hθs0.le)

lemma small_of_nus (H : StepOk d β h) {X : Finset V} (hX : d.nus X ≤ 1) : (∀ i, ((d.Y i ∩ X).card : ℝ) ≤ d.Ms i) ∧ ((d.P ∩ X).card : ℝ) ≤ d.θs := by
  have h1 : ∀ i, 0 ≤ ((d.Y i ∩ X).card : ℝ) / d.Ms i := fun i => div_nonneg (Nat.cast_nonneg _) (H.hMs0 i).le
  have h2 : 0 ≤ ((d.P ∩ X).card : ℝ) / d.θs := div_nonneg (Nat.cast_nonneg _) H.hθs0.le
  unfold nus at hX
  constructor
  · intro i
    have h3 := single_le_sum (f := fun i => ((d.Y i ∩ X).card : ℝ) / d.Ms i) (fun i _ => h1 i) (mem_univ i)
    have : ((d.Y i ∩ X).card : ℝ) / d.Ms i ≤ 1 := by linarith
    rwa [div_le_one (H.hMs0 i)] at this
  · have : ((d.P ∩ X).card : ℝ) / d.θs ≤ 1 := by linarith [sum_nonneg fun i (_ : i ∈ (univ : Finset I)) => h1 i]
    rwa [div_le_one H.hθs0] at this

lemma δ_T (H : StepOk d β h) {T : ℝ} (hT : T ≤ 1 / d.τ) : d.δ * T ≤ d.lam := by
  have hτ := H.ok.hτ
  have : d.δ * T ≤ d.δ * (1 / d.τ) := mul_le_mul_of_nonneg_left hT (δ_nonneg H.ok)
  have e : d.δ * (1 / d.τ) = d.lam := by unfold δ; field_simp
  linarith

lemma δ_le (H : StepOk d β h) : d.δ ≤ d.lam := by
  unfold δ; have := mul_le_mul_of_nonneg_left H.hτ1 H.ok.hlam; linarith

lemma Tν_nonneg (H : StepOk d β h) : 0 ≤ d.Tν := (nu_nonneg H.ok _).trans H.hν3

lemma co_le (H : StepOk d β h) (k : ℕ) : d.co k ≤ (8 * k + 2) * d.lam := by
  have h1 := δ_T H H.hν5
  have h2 := δ_le H
  unfold co
  have : (k:ℝ) * (3 * (d.lam + d.δ) + 2 * (d.δ * d.Tν)) ≤ k * (8 * d.lam) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith

/-- the balls of the region lie in the old balls and are not crowded -/
structure Unc (d : Dat V I) (β : V → Finset V) (R : Finset V) : Prop where
  s : ∀ v ∈ R, ball d.G d.t R v (d.b₁ + d.ω) ⊆ β v
  u : ∀ v ∈ R, ∀ i, ((d.Y i ∩ ball d.G d.t R v (d.b₁ + d.ω)).card : ℝ) ≤ d.Mb i

lemma Unc.mono {R S : Finset V} (hR : Unc d β R) (hS : S ⊆ R) : Unc d β S :=
  ⟨fun v hv => (ball_region_mono hS).trans (hR.s v (hS hv)),
   fun v hv i => le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left (ball_region_mono hS))) (hR.u v (hS hv) i)⟩

lemma stage2 (H : StepOk d β h) : ∀ n : ℕ, ∀ R : Finset V, R.card ≤ n → Unc d β R →
    Settled d.G d.Y d.P d.A₀ d.t d.b₁ d.Ms d.θs R →
    d.Sol R (d.co h + d.lam + d.δ + d.δ * d.nu R) ((4 * h + 1) * d.J * d.nu R) := by
  have hok := H.ok
  have hδ := δ_nonneg hok
  have hκ := hok.hJ.le
  have hT := Tν_nonneg H
  have hco := co_nonneg hok hT h
  have hl := hok.hlam
  intro n
  induction n with
  | zero =>
    intro R hn _ _
    have : R = ∅ := by simpa using hn
    subst this
    have hν := nu_nonneg hok (∅ : Finset V)
    refine Solv.leaf hok.hp hok.hκ hok.hκs (by positivity) (by positivity) (Or.inr (by simp))
  | succ n ih =>
    intro R hn hty hset
    have hν := nu_nonneg hok R
    by_cases hall : ∀ x ∈ R, x ∈ d.A₀ ∨ d.nu (ball d.G d.t R x d.b') ≤ 1
    · refine Solv.leaf hok.hp hok.hκ hok.hκs (by positivity) (by positivity) (Or.inr ⟨d.t, fun v hv => ?_⟩)
      rcases hall v hv with hA | hs
      · obtain ⟨h1, h2⟩ := hset v hv hA
        exact Small.mono ⟨fun i => (h1 i).trans (hok.hMs i), h2.trans hok.hθs⟩ (ball_mono (by have := hok.hb1; omega))
      · exact small_of_nu hok hs
    · simp only [not_forall, not_or, not_le] at hall
      obtain ⟨x, hx, hxA, hbad⟩ := hall
      have hR1 : 1 ≤ d.nu R := hbad.le.trans (nu_mono hok ball_sub)
      have hδν : 0 ≤ d.δ * d.nu R := mul_nonneg hδ hν
      have hbb : ball d.G d.t R x d.b₁ ⊆ ball d.G d.t R x (d.b₁ + d.ω) := ball_mono (by omega)
      have hYb : ∀ i, ((d.Y i ∩ ball d.G d.t R x d.b₁).card : ℝ) ≤ d.Mb i := fun i =>
        le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hbb)) (hty.u x hx i)
      refine cut_step (Mb := d.Mb) (O := d.O) (s := d.s) (n := d.n) (lam := d.lam) (τ := d.τ) (lo := d.b') (hi := d.b₁)
        (a₁ := d.co h) (a₂ := d.co h + d.lam + d.δ + d.δ * (d.nu R - 1))
        hok.hp hok.hκ hok.hκi hok.hpp hok.hκs hok.hnum (hleaf hok) hset (Fam.ball x : Fam d.G d.t R _) hok.hJ (Or.inl (le_refl d.J))
        hYb
        (le_trans (by exact_mod_cast card_le_card inter_subset_left) H.hPO)
        (le_trans (by exact_mod_cast card_le_card inter_subset_left) H.hPs) ?_ hok.hlam hok.hτ hok.hpow hco
        (by nlinarith) (by unfold δ at *; linarith) (by unfold δ at *; linarith) ?_
      · have : ((d.b' + d.ω : ℕ) : ℝ) ≤ d.b₁ := by exact_mod_cast hok.hb1
        push_cast at this; linarith [hok.hω]
      intro r hr1 hr2 X hX
      have hU : 1 < d.nu (ball d.G d.t R x (r-1)) := hbad.trans_le (nu_mono hok (ball_mono (by omega)))
      have hQ : d.nu (X ∩ ball d.G d.t R x (r-1)) ≤ d.nu (ball d.G d.t R x (r-1)) := nu_mono hok inter_subset_right
      have hS : X \ ball d.G d.t R x r ⊆ R := sdiff_subset.trans hX
      have hadd : d.nu (ball d.G d.t R x (r-1)) + d.nu (X \ ball d.G d.t R x r) ≤ d.nu R :=
        nu_add hok ((sdiff_disjoint.mono_right (ball_mono (by omega))).symm) ball_sub hS
      have hcard : (X \ ball d.G d.t R x r).card < R.card := card_lt_card ⟨hS, fun hh => (mem_sdiff.mp (hh hx)).2 (self_mem hx)⟩
      have hreg : Reg d (X ∩ ball d.G d.t R x (r-1)) :=
        ⟨fun i => le_trans (cint (inter_subset_right.trans (ball_mono (by omega)))) (hYb i),
          le_trans (by exact_mod_cast card_le_card inter_subset_left) H.hPs, le_trans (by exact_mod_cast card_le_card inter_subset_left) H.hPO,
          hset.mono (inter_subset_left.trans hX), (nu_mono hok (subset_univ _)).trans H.hν3⟩
      refine ⟨_, _, node hok hT h _ hreg ((nu_mono hok (subset_univ _)).trans H.hν1),
        (ih _ (by omega) (hty.mono hS) (hset.mono hS)).mono hok.hp hok.hκ hok.hκs ?_ ?_ (le_refl _), ?_⟩
      · have := nu_nonneg hok (X \ ball d.G d.t R x r); nlinarith
      · have := mul_le_mul_of_nonneg_left (show d.nu (X \ ball d.G d.t R x r) ≤ d.nu R - 1 by linarith) hδ
        linarith
      · have hk0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
        set q := d.nu (X ∩ ball d.G d.t R x (r-1))
        set b := d.nu (ball d.G d.t R x (r-1))
        set v := d.nu (X \ ball d.G d.t R x r)
        have i1 : 4 * (h:ℝ) * q + (4 * h + 1) * v + 1 ≤ (4 * h + 1) * d.nu R := by
          have j1 : 4 * (h:ℝ) * q ≤ 4 * h * b := mul_le_mul_of_nonneg_left hQ (by positivity)
          have j3 : (4 * (h:ℝ) + 1) * (b + v) ≤ (4 * h + 1) * d.nu R := mul_le_mul_of_nonneg_left hadd (by positivity)
          linarith
        have := mul_le_mul_of_nonneg_right i1 hκ
        linarith

/-- the same data when nothing is repairable -/
def bare (d : Dat V I) : Dat V I := { d with A₀ := ∅, κs := fun _ => 0 }

lemma bare_ok (h : d.Ok) : (bare d).Ok :=
  { h with hκs := fun _ => le_refl _, hnum := fun z hz => absurd hz (notMem_empty z) }

lemma stage1 (H : StepOk d β h) : ∀ n : ℕ, ∀ R : Finset V, R.card ≤ n → Unc d β R →
    d.Sol R (d.co h + 2 * (d.lam + d.δ) + d.δ * d.Tν + d.δ * d.nus R) ((4 * h + 1) * d.J * d.nu R) := by
  have hok := H.ok
  have hδ := δ_nonneg hok
  have hκ := hok.hJ.le
  have hT := Tν_nonneg H
  have hco := co_nonneg hok hT h
  have hl := hok.hlam
  have hδT : 0 ≤ d.δ * d.Tν := mul_nonneg hδ hT
  intro n
  induction n with
  | zero =>
    intro R hn _
    have : R = ∅ := by simpa using hn
    subst this
    have hν := nu_nonneg hok (∅ : Finset V)
    have hν' := nus_nonneg H (∅ : Finset V)
    refine Solv.leaf hok.hp hok.hκ hok.hκs (by positivity) (by positivity) (Or.inr (by simp))
  | succ n ih =>
    intro R hn hty
    have hν := nu_nonneg hok R
    have hν' := nus_nonneg H R
    have hδν : 0 ≤ d.δ * d.nus R := mul_nonneg hδ hν'
    by_cases hall : ∀ x ∈ R, x ∈ d.A₀ → d.nus (ball d.G d.t R x d.b₁) ≤ 1
    · refine (stage2 H _ R (le_refl _) hty fun z hz hA => small_of_nus H (hall z hz hA)).mono hok.hp hok.hκ hok.hκs (by positivity) ?_ (le_refl _)
      have := mul_le_mul_of_nonneg_left ((nu_mono hok (subset_univ R)).trans H.hν3) hδ
      linarith
    · simp only [not_forall, not_le] at hall
      obtain ⟨x, hx, hxA, hbad⟩ := hall
      have hR1 : 1 ≤ d.nus R := hbad.le.trans (nus_mono H ball_sub)
      have hPβ : ∀ Y ⊆ β x, (((d.P \ ∅) ∩ Y).card : ℝ) ≤ d.O := fun Y hY =>
        le_trans (by exact_mod_cast card_le_card (inter_subset_inter sdiff_subset hY)) ((H.hA x).mp hxA)
      refine cut_step (A₀ := ∅) (ty := d.t) (b₁ := d.b₁) (Ms := d.Ms) (θs := d.θs) (J := d.J) (J' := 0)
        (Mb := d.Mb) (O := d.O) (s := d.s) (n := d.n) (lam := d.lam) (τ := d.τ) (lo := d.b₁) (hi := d.b₁ + d.ω)
        (a₁ := d.co h) (a₂ := d.co h + 2 * (d.lam + d.δ) + d.δ * d.Tν + d.δ * (d.nus R - 1))
        hok.hp hok.hκ hok.hκi hok.hpp hok.hκs (fun z hz => absurd hz (notMem_empty z)) (hleaf hok) (fun z _ hz => absurd hz (notMem_empty z))
        (Fam.ball x : Fam d.G d.t R _) hok.hJ (Or.inr ⟨rfl, le_refl _⟩)
        (hty.u x hx)
        (hPβ _ (hty.s x hx))
        (le_trans (by exact_mod_cast card_le_card inter_subset_left) H.hPs) ?_ hok.hlam hok.hτ hok.hpow hco
        (by nlinarith) (by unfold δ at *; linarith) (by unfold δ at *; linarith) ?_
      · push_cast; linarith [hok.hω]
      intro r hr1 hr2 X hX
      have hU : 1 < d.nus (ball d.G d.t R x (r-1)) := hbad.trans_le (nus_mono H (ball_mono (by omega)))
      have hS : X \ ball d.G d.t R x r ⊆ R := sdiff_subset.trans hX
      have hadd : d.nus (ball d.G d.t R x (r-1)) + d.nus (X \ ball d.G d.t R x r) ≤ d.nus R :=
        nus_add H ((sdiff_disjoint.mono_right (ball_mono (by omega))).symm) ball_sub hS
      have hcard : (X \ ball d.G d.t R x r).card < R.card := card_lt_card ⟨hS, fun hh => (mem_sdiff.mp (hh hx)).2 (self_mem hx)⟩
      have hQb : X ∩ ball d.G d.t R x (r-1) ⊆ ball d.G d.t R x (d.b₁ + d.ω) := inter_subset_right.trans (ball_mono (by omega))
      have hreg : Reg (bare d) (X ∩ ball d.G d.t R x (r-1)) :=
        ⟨fun i => le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left hQb)) (hty.u x hx i),
          le_trans (by exact_mod_cast card_le_card inter_subset_left) H.hPs, hPβ _ (hQb.trans (hty.s x hx)),
          fun z _ hz => absurd hz (notMem_empty z), (nu_mono hok (subset_univ _)).trans H.hν3⟩
      have hnode := node (d := bare d) (bare_ok hok) hT h _ hreg ((nu_mono hok (subset_univ _)).trans H.hν1)
      refine ⟨0, _, Solv.bare hnode, (ih _ (by omega) (hty.mono hS)).mono hok.hp hok.hκ hok.hκs ?_ ?_ (le_refl _), ?_⟩
      · have := nus_nonneg H (X \ ball d.G d.t R x r); positivity
      · have := mul_le_mul_of_nonneg_left (show d.nus (X \ ball d.G d.t R x r) ≤ d.nus R - 1 by linarith) hδ
        linarith
      · have hk0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left (nu_mono hok hS) (show 0 ≤ (4 * (h:ℝ) + 1) * d.J by positivity)
        linarith

lemma stage1' (H : StepOk d β h) (R : Finset V) (hty : Unc d β R) :
    d.Sol R ((8 * h + 8) * d.lam) ((4 * h + 1) * d.J * d.nu R) := by
  have hok := H.ok
  have hδ := δ_nonneg hok
  have hT := Tν_nonneg H
  have hco := co_nonneg hok hT h
  have hl := hok.hlam
  have h1 := δ_T H H.hν5
  have h2 := δ_T H ((nus_mono H (subset_univ R)).trans H.hν4)
  have h3 := δ_le H
  have h4 := co_le H h
  have := mul_nonneg hδ hT
  have := mul_nonneg hδ (nus_nonneg H R)
  exact (stage1 H _ R (le_refl _) hty).mono hok.hp hok.hκ hok.hκs (by positivity) (by linarith) (le_refl _)

/-- old leaf of one type: one cut separates the crowded vertices -/
theorem region_step (H : StepOk d β h) (R : Finset V) (hR : ∀ v ∈ R, ball d.G d.t R v (d.b₁ + 2 * d.ω) ⊆ β v) :
    d.Sol R ((8 * h + 10) * d.lam) ((4 * h + 1) * d.J * d.nu R) := by
  have hok := H.ok
  have hl := hok.hlam
  have h3 := δ_le H
  have hδ := δ_nonneg hok
  have hJ := hok.hJ.le
  have hk0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  set U : ℕ → Finset V := fun r => R.filter fun v => ∃ i, d.Mb i < ((d.Y i ∩ ball d.G d.t R v r).card : ℝ) with hU
  have hF : Fam d.G (!d.t) R U := by
    refine ⟨fun m v hv => ?_, fun m => filter_subset _ _, fun m u hu y hy ha => ?_⟩
    · obtain ⟨h1, i, h2⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨h1, i, h2.trans_le (cint ball_mono_succ)⟩
    · obtain ⟨h1, i, h2⟩ := mem_filter.mp hu
      have ha' : adj d.G d.t y u := by
        unfold adj at ha ⊢; cases ht : d.t <;> simpa [ht] using ha
      exact mem_filter.mpr ⟨hy, i, h2.trans_le (by exact_mod_cast card_le_card (inter_subset_inter_left (ball_pre hy h1 ha' m)))⟩
  have hUC : ∀ r ≤ d.b₁ + 2 * d.ω, U r ⊆ d.Cr β := by
    intro r hr v hv
    obtain ⟨h1, i, h2⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _, i, h2.trans_le (by exact_mod_cast card_le_card (inter_subset_inter_left ((ball_mono hr).trans (hR v h1))))⟩
  have hUm : ∀ r ≤ d.b₁ + 2 * d.ω, ∀ i, ((d.Y i ∩ U r).card : ℝ) ≤ d.Mb i := fun r hr i =>
    le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left (hUC r hr))) (H.hc1 i)
  have hUP : ∀ r ≤ d.b₁ + 2 * d.ω, ((d.P ∩ U r).card : ℝ) ≤ d.O := fun r hr =>
    le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left (hUC r hr))) H.hc2
  refine cut_step (A₀ := ∅) (ty := d.t) (b₁ := d.b₁) (Ms := d.Ms) (θs := d.θs) (J := d.J) (J' := 0)
    (Mb := d.Mb) (O := d.O) (s := d.s) (n := d.n) (lam := d.lam) (τ := d.τ) (lo := d.b₁ + d.ω) (hi := d.b₁ + 2 * d.ω)
    (a₁ := (8 * h + 8) * d.lam) (a₂ := (8 * h + 8) * d.lam)
    hok.hp hok.hκ hok.hκi hok.hpp hok.hκs (fun z hz => absurd hz (notMem_empty z)) (hleaf hok) (fun z _ hz => absurd hz (notMem_empty z))
    hF hok.hJ (Or.inr ⟨rfl, le_refl _⟩) (hUm _ (le_refl _)) (by rw [sdiff_empty]; exact hUP _ (le_refl _))
    (le_trans (by exact_mod_cast card_le_card inter_subset_left) H.hPs) ?_ hok.hlam hok.hτ hok.hpow (by positivity) (by positivity)
    (by unfold δ at h3; linarith) (by unfold δ at h3; linarith) ?_
  · push_cast; linarith [hok.hω]
  intro r hr1 hr2 X hX
  have hQR : X ∩ U (r-1) ⊆ R := inter_subset_left.trans hX
  have hS : X \ U r ⊆ R := sdiff_subset.trans hX
  have hadd : d.nu (X ∩ U (r-1)) + d.nu (X \ U r) ≤ d.nu R :=
    nu_add hok ((sdiff_disjoint.mono_right (inter_subset_right.trans (hF.le (by omega)))).symm) hQR hS
  have hbβ : ∀ v ∈ R, ball d.G d.t R v (d.b₁ + d.ω) ⊆ β v := fun v hv => (ball_mono (by omega)).trans (hR v hv)
  refine ⟨_, _, stage1' H _ ⟨fun v hv => (ball_region_mono hQR).trans (hbβ v (hQR hv)), fun v hv i => ?_⟩,
    stage1' H _ ⟨fun v hv => (ball_region_mono hS).trans (hbβ v (hS hv)), fun v hv i => ?_⟩, ?_⟩
  · refine le_trans (cint (ball_sub.trans inter_subset_right)) (hUm (r-1) (by omega) i)
  · obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    have h4 : ((d.Y i ∩ ball d.G d.t R v r).card : ℝ) ≤ d.Mb i := by
      by_contra hc; exact h2 (mem_filter.mpr ⟨hX h1, i, not_le.mp hc⟩)
    exact le_trans (by exact_mod_cast card_le_card (inter_subset_inter_left ((ball_region_mono hS).trans (ball_mono (by omega))))) h4
  · have := mul_le_mul_of_nonneg_left hadd (show 0 ≤ (4 * (h:ℝ) + 1) * d.J by positivity)
    linarith

/-- all leaves of an old decomposition at once -/
theorem split_step (hok : d.Ok) {Old : Finset V → Prop} {a k : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hold : ∀ S, Old S → d.Sol S a (k * d.nu S)) {R F : Finset V} (hs : Split d.G Old R F) :
    ∀ u : V → ℝ, (∀ y, 0 ≤ u y) → ∃ D ⊆ R, (∃ E ⊆ R, Disjoint E d.P ∧ (∀ i, ((d.Y i ∩ E).card : ℝ) ≤ k * d.nu R * d.κs i) ∧ Disjoint D d.P ∧
      Split d.G d.Leaf R (F ∪ (D ∪ E))) ∧ Phi d.p u D ≤ Psi d.p d.κ a u R := by
  induction hs with
  | done R hR =>
    intro u hu
    obtain ⟨D, h1, ⟨E, h2, h3, h4, h5, h6⟩, h7⟩ := hold R hR u hu
    exact ⟨D, h1, ⟨E, h2, h3, h4, h5, by simpa using h6⟩, h7⟩
  | cut t Q L R₂ F₁ F₂ hQL hQR hLR hno _ _ i1 i2 =>
    intro u hu
    obtain ⟨D₁, D₂, hD1, hD2, ⟨E₁, e1, e2, e3, e4, e5⟩, ⟨E₂, f1, f2, f3, f4, f5⟩, hc⟩ := combine (p := d.p) (κ := d.κ) (A := a) (a₁ := a) (a₂ := a) (lam := 0) (δ := 0)
      (u := u) (R := Q ∪ L ∪ R₂) (B := Q) (Q := Q) (L := ∅) (R₂ := R₂) hok.hp hok.hκ hu
      (subset_union_left.trans subset_union_left) (Subset.refl _) (empty_subset _) subset_union_right (disjoint_empty_left _) hQR.symm (disjoint_empty_left _)
      (by simp [T]) ha ha (le_refl _) (le_refl _) (by linarith) (by linarith)
      (by simp [T]) i1 i2
    rw [empty_union] at hc
    refine ⟨D₁ ∪ D₂, union_subset (hD1.trans (subset_union_left.trans subset_union_left)) (hD2.trans subset_union_right),
      ⟨E₁ ∪ E₂, union_subset (e1.trans (subset_union_left.trans subset_union_left)) (f1.trans subset_union_right),
        disjoint_union_left.mpr ⟨e2, f2⟩, ?_, disjoint_union_left.mpr ⟨e4, f4⟩, ?_⟩, hc⟩
    · intro i
      have h1 : ((d.Y i ∩ (E₁ ∪ E₂)).card : ℝ) ≤ (d.Y i ∩ E₁).card + (d.Y i ∩ E₂).card := by
        rw [inter_union_distrib_left]; exact_mod_cast card_union_le _ _
      have h2 : d.nu Q + d.nu R₂ ≤ d.nu (Q ∪ L ∪ R₂) := nu_add hok hQR (subset_union_left.trans subset_union_left) subset_union_right
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hk) (hok.hκs i)
      linarith [e3 i, f3 i]
    · have := Split.cut (G := d.G) (Leaf := d.Leaf) t Q L R₂ _ _ hQL hQR hLR hno e5 f5
      have e : L ∪ (F₁ ∪ (D₁ ∪ E₁)) ∪ (F₂ ∪ (D₂ ∪ E₂)) = L ∪ F₁ ∪ F₂ ∪ (D₁ ∪ D₂ ∪ (E₁ ∪ E₂)) := by
        ext v; simp only [mem_union]; tauto
      rwa [e] at this
end Dat

end Decomp
