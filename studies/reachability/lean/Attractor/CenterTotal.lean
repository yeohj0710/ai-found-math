import Attractor.CenterCharge
open Finset Classical
noncomputable section
namespace Attractor.CC

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α]
variable {T : ℤ → α} {K n u m k i j : ℕ} {σ : Equiv.Perm (Key K α)}
variable {a b p t : ℤ} {d : Bool} {P : Finset ℤ} {μ : ℤ → ℝ}
set_option maxHeartbeats 600000
variable {U L : List α} {l : ℕ}
variable {x : Cell α}
variable {v : Dir}

lemma tagged {β γ : Type} [DecidableEq β] [DecidableEq γ] (F : Finset β) (f : β → Finset γ) :
    (F.biUnion fun b => (f b).image (fun z => (b,z))).card = ∑ b ∈ F, (f b).card := by
  rw [card_biUnion]
  · exact sum_congr rfl fun b _ => card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)
  intro x _ y _ ne
  apply disjoint_left.mpr
  intro p hx hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,e⟩ := mem_image.mp hy
  exact ne (congrArg Prod.fst e.symm)

lemma tree_cost (σ : Orders K α) (T : ℤ → α) (hm : 8*u ≤ m) (N : ℕ)
    (hn : ∀ U ∈ cores σ T u, lev T u m U < N) :
    (codeC σ T u m).length ≤ 4 * (2 * ((leaves σ T u m false).card + (leaves σ T u m true).card) +
      ∑ j ∈ range N, (crit σ T u m (2^j)).card) := by
  apply (codeC_length σ T hm).trans
  apply Nat.mul_le_mul_left
  unfold leaves crit
  simp_rw [tagged]
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_comm (s:=range N)]
  apply Nat.add_le_add
  · exact le_rfl
  apply sum_le_sum
  intro U hU
  let J := (range (lev T u m U)).filter
    fun j => 2^(j+1) < min (LL T u m U).card (RR T u m U).card
  let c (j) := ((occ T u m U (2^j)).filter fun _ =>
    2^j < min (LL T u m U).card (RR T u m U).card).card
  have sub : J.image Nat.succ ⊆ range N := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.succ_lt_succ (mem_range.mp (mem_filter.mp hj).1) |>.trans_le (hn U hU))
  refine le_trans ?_ (sum_le_sum_of_subset (f:=c) sub)
  rw [sum_image (Function.Injective.injOn Nat.succ_injective)]
  exact le_of_eq (sum_congr rfl fun j hj => by
    have e := (mem_filter.mp hj).2
    simp [c,Nat.succ_eq_add_one,(lt_min_iff.mp e).1,(lt_min_iff.mp e).2])

lemma dirs : Fintype.card Dir = 3 := by decide
def cost (B : ∀ v, Pot n T P μ v) (i : ℕ) := mass P μ + ∑ v, dropCost (B v) i
lemma cost_nn (M : Marked n T P μ) (B : ∀ v, Pot n T P μ v) (i : ℕ) : 0 ≤ cost B i :=
  add_nonneg (zero_le_one.trans (mass_pos M).2) (sum_nonneg fun v _ =>
    sum_nonneg fun p hp => mul_nonneg (M.pos _ hp).le (le_max_left _ _))

lemma combine {Ω : Type} [Fintype Ω] (L : Ω → ℝ) (F : Ω → ℕ → Dir → ℝ)
    (D : Dir → ℝ) (G : ℝ) (N : ℕ) (g : 0 ≤ G) (z : 0 ≤ ∑ v, D v)
    (h : ∑ σ, L σ ≤ 40000 * G * Fintype.card Ω)
    (a : ∀ v, ∑ σ, ∑ j ∈ range N, F σ j v ≤
      (50000000000 * G + 1100000 * D v) * Fintype.card Ω) :
    ∑ σ, 4 * (2 * (L σ + L σ) + ∑ j ∈ range N, ∑ v, F σ j v) ≤
      1000000000000 * (G + ∑ v, D v) * Fintype.card Ω := by
  have H := sum_le_sum (s:=univ) (fun v _ => a v)
  rw [sum_comm,← sum_mul,sum_add_distrib,sum_const,card_univ,dirs,nsmul_eq_mul,← mul_sum] at H
  push_cast at H
  have r : (0:ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib]
  have swap (σ : Ω) : ∑ j ∈ range N, ∑ v, F σ j v = ∑ v, ∑ j ∈ range N, F σ j v := sum_comm
  simp_rw [swap]
  linarith only [h,H,mul_nonneg g r,mul_nonneg z r]

lemma single_order (M : Marked n T P μ) (B : ∀ v, Pot n T P μ v)
    (hK : 4*2^i ≤ K) (h : 24*2^i ≤ m) (h' : m ≤ 42*2^i) (N : ℕ)
    (hn : ∀ (σ : Orders K α) (U), U ∈ cores σ T (2^i) → lev T (2^i) m U < N) (σ : Orders K α) :
    ((codeC σ T (2^i) m).length : ℝ) ≤
      4 * (2 * (loadC σ T (2^i) P μ + loadC σ T (2^i) P μ) +
        ∑ j ∈ range N, ∑ v, (budget (B v) σ i * decay j + loss (B v) σ i j)) := by
  have hm : 8*2^i ≤ m := by omega
  have q := Nat.cast_le (α:=ℝ) |>.mpr (tree_cost σ T hm N (hn σ))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum] at q
  apply q.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add (leaves_bound M (by positivity) hK hm h' σ false)
      (leaves_bound M (by positivity) hK hm h' σ true)
  exact sum_le_sum fun j _ => per_level M B σ hK h h' j

lemma avg_bound (M : Marked n T P μ) (B : ∀ v, Pot n T P μ v)
    (hK : 4*2^i ≤ K) (h : 24*2^i ≤ m) (h' : m ≤ 42*2^i) (N : ℕ)
    (hn : ∀ (σ : Orders K α) (U), U ∈ cores σ T (2^i) → lev T (2^i) m U < N) :
    ∑ σ : Orders K α, ((codeC σ T (2^i) m).length : ℝ) ≤
      1000000000000 * cost B i * Fintype.card (Orders K α) := by
  let u : ℕ := 2^i
  have hu : 0 < (2:ℕ)^i := by positivity
  have hm : 8*2^i ≤ m := by omega
  have one (σ : Orders K α) := single_order M B hK h h' N hn σ
  let R := (Fintype.card (Orders K α) : ℝ)
  have C : ∑ σ : Orders K α, loadC σ T u P μ ≤ 40000 * mass P μ * R :=
    weighted T hu hK P μ (fun p => p-128*(u:ℤ)) (fun p hp => (M.pos _ hp).le)
  have z : 0 ≤ ∑ v, dropCost (B v) i := sum_nonneg fun v _ =>
    sum_nonneg fun p hp => mul_nonneg (M.pos p hp).le (le_max_left _ _)
  have comb := combine (Ω:=Orders K α) (fun σ => loadC σ T u P μ)
    (fun σ j v => budget (B v) σ i * decay j + loss (B v) σ i j)
    (fun v => dropCost (B v) i) (mass P μ) N (zero_le_one.trans (mass_pos M).2) z C
    (fun v => avg_dir M (B v) hK N)
  exact (sum_le_sum (s:=(univ : Finset (Orders K α))) (fun σ _ => one σ)).trans comb

lemma avg_step (M : Marked n T P μ) (B : ∀ v, Pot n T P μ v)
    (hK : 4*2^i ≤ K) (h : 24*2^i ≤ m) (h' : m ≤ 42*2^i) :
    ∑ σ : Orders K α, ((codeC σ T (2^i) m).length : ℝ) ≤
      1000000000000 * cost B i * Fintype.card (Orders K α) := by
  let u : ℕ := 2^i
  let N := (∑ σ : Orders K α, ∑ U ∈ cores σ T u, lev T u m U) + 1
  have hn (σ : Orders K α) (U) (hU : U ∈ cores σ T u) : lev T u m U < N :=
    Nat.lt_succ_of_le ((single_le_sum (f:=lev T u m) (fun _ _ => Nat.zero_le _) hU).trans
      (single_le_sum (f:=fun σ => ∑ U ∈ cores σ T u, lev T u m U) (fun _ _ => Nat.zero_le _) (mem_univ σ)))
  exact avg_bound M B hK h h' N hn

lemma total_size (M : Marked n T P μ) :
    ∑ σ : Orders n α, ∑ s ∈ steps n,
        ((codeC σ T (2^s.1) ((24+6*s.2)*2^s.1)).length : ℝ) ≤
      15000000000000000 * mass P μ * Real.logb 2 (n+2) * Fintype.card (Orders n α) := by
  let L := Real.logb 2 ((n:ℝ)+2)
  let N := ⌊L⌋₊ + 1
  have hL : 1 ≤ L := log_one n
  have hN : (N:ℝ) ≤ 2 * L := by
    unfold N
    push_cast
    linarith only [Nat.floor_le (zero_le_one.trans hL),hL]
  have sub : steps n ⊆ range N ×ˢ range 4 := by
    intro s hs
    obtain ⟨hs,lt⟩ := mem_filter.mp hs
    have small : (2:ℕ)^s.1 ≤ n := by
      have le : 1 ≤ 24+6*s.2 := by omega
      exact le_trans (by simpa using Nat.mul_le_mul_right (2^s.1) le) lt.le
    have e : (s.1:ℝ) ≤ L := by
      apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
      rw [Real.rpow_natCast]
      exact le_trans (by exact_mod_cast small : (2:ℝ)^s.1 ≤ n)
        (le_add_of_nonneg_right (by norm_num))
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor e)),(mem_product.mp hs).2⟩

  let B (v : Dir) := Classical.choice (get_pot M v)
  have g : 0 ≤ mass P μ := zero_le_one.trans (mass_pos M).2
  have scale : ∑ i ∈ range N, cost B i ≤ 3750 * mass P μ * L := by
    have tele (v : Dir) : ∑ i ∈ range N, dropCost (B v) i ≤ 400 * mass P μ * (L+N) :=
      (B v).tele N
    have H := sum_le_sum (s:=univ) (fun v _ => tele v)
    rw [sum_comm,sum_const,card_univ,dirs,nsmul_eq_mul] at H
    push_cast at H
    unfold cost
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    linarith only [H,mul_le_mul_of_nonneg_left hN g,mul_nonneg g (zero_le_one.trans hL)]
  have t : ∑ s ∈ steps n, cost B s.1 ≤ 4 * (3750 * mass P μ * L) := by
    calc
      _ ≤ ∑ s ∈ range N ×ˢ range 4, cost B s.1 := sum_le_sum_of_subset_of_nonneg sub fun s _ _ => cost_nn M B s.1
      _ ≤ _ := by
        rw [sum_product]
        simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
        exact mul_le_mul_of_nonneg_left scale (by norm_num)
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ steps n, 1000000000000 * cost B s.1 * Fintype.card (Orders n α) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hs,lt⟩ := mem_filter.mp hs
      have r := mem_range.mp (mem_product.mp hs).2
      have l := Nat.mul_le_mul_right (2^s.1) (show 24 ≤ 24+6*s.2 by omega)
      have q := Nat.mul_le_mul_right (2^s.1) (show 24+6*s.2 ≤ 42 by omega)
      exact avg_step M B (by omega) l q
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      change _ ≤ 15000000000000000 * mass P μ * L
      linarith only [t]
end Attractor.CC
