import Attractor.RunsCharge
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T : ℤ → α} {u n m : ℕ} {d : Bool}
variable [Zero α] [LinearOrder α] [Fintype α]
variable {k j i N B : ℕ} {p : ℤ} {x : Cell α}
variable {P : Finset ℤ} {μ : ℤ → ℝ}

lemma fee_sum {β : Type} (F : Finset β) (R : β → ℤ → Prop) (P : Finset ℤ) (μ : ℤ → ℝ) :
    ∑ z ∈ F, fee P μ (R z) =
      ∑ p ∈ P, μ p * ((F.filter fun z => R z p).card : ℝ) := by
  unfold fee
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

lemma special_sum (M : Marked n T P μ) (N B : ℕ) :
    ∑ i ∈ range N, ∑ j ∈ range B, fee P μ (specialAt T i j) ≤
      84 * mass P μ * N := by
  let R (z : ℕ × ℕ) := specialAt T z.1 z.2
  have hh := fee_sum (range N ×ˢ range B) R P μ
  rw [sum_product] at hh
  calc
    _ = _ := hh
    _ ≤ ∑ p ∈ P, μ p * (84*(N:ℝ)) := sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (special_count T p N B) (M.pos p hp).le
    _ = _ := by rw [← sum_mul,mass]; ring

def dropLog (H : Pot n T P μ d) (i : ℕ) (p : ℤ) :=
  max 0 (Real.logb 2 (H.Z i p / H.Z (i+7) p))

lemma falls_count (H : Pot n T P μ d) (hp : p ∈ P) (i B : ℕ) :
    (((range B).filter (fun j => falls H i j p)).card : ℝ) ≤ 1 + 3 * dropLog H i p := by
  let J := (range B).filter (fun j => falls H i j p)
  have h : ((J.erase 0).card : ℝ) ≤ 3 * dropLog H i p := by
    apply level_count (H.pos i p hp) (H.pos (i+7) p hp)
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    exact ⟨by omega,(mem_filter.mp hj).2⟩
  have le : J.card ≤ 1+(J.erase 0).card := by
    by_cases z : 0 ∈ J
    · rw [card_erase_of_mem z]; omega
    · rw [erase_eq_of_notMem z]; omega
  exact le_trans (by exact_mod_cast le : (J.card : ℝ) ≤ 1+((J.erase 0).card : ℝ))
    (add_le_add_right h _)

lemma falls_sum (M : Marked n T P μ) (H : Pot n T P μ d) (N B : ℕ) :
    ∑ i ∈ range N, ∑ j ∈ range B, fee P μ (falls H i j) ≤
      mass P μ * N + 1200 * mass P μ * (Real.logb 2 (n+2) + N) := by
  have one (i : ℕ) : ∑ j ∈ range B, fee P μ (falls H i j) ≤
      mass P μ + 3 * ∑ p ∈ P, μ p * dropLog H i p := by
    rw [fee_sum]
    calc
      _ ≤ ∑ p ∈ P, μ p * (1+3*dropLog H i p) := sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (falls_count H hp i B) (M.pos p hp).le
      _ = _ := by
        rw [mass,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun p _ => by ring
  have tele : ∑ i ∈ range N, ∑ p ∈ P, μ p * dropLog H i p ≤
      400 * mass P μ * (Real.logb 2 (n+2) + N) := H.tele N
  apply (sum_le_sum (s:=range N) (fun i _ => one i)).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  linarith only [tele]

lemma log_one (n : ℕ) : 1 ≤ Real.logb 2 ((n:ℝ)+2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one]
  exact le_add_of_nonneg_left (by positivity)

lemma occ_sum (M : Marked n T P μ) (N B : ℕ) :
    ∑ i ∈ range N, ∑ j ∈ range B, ((occupied T (2^i) j).card : ℝ) ≤
      7000000 * mass P μ * (Real.logb 2 (n+2) + N) := by
  obtain ⟨H⟩ := get_pot M false
  obtain ⟨K⟩ := get_pot M true
  have g : 0 ≤ mass P μ := zero_le_one.trans (mass_pos M).2
  have e : ∑ i ∈ range N, ∑ j ∈ range B, 600000 * mass P μ * decay j ≤
      3000000 * mass P μ * N := by
    have h : ∑ j ∈ range B, decay j ≤ 5 := level_sum B
    simp only [← mul_sum,sum_const,card_range,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg g (Nat.cast_nonneg N : (0:ℝ) ≤ N))]
  have hl : 0 ≤ Real.logb 2 ((n:ℝ)+2) := zero_le_one.trans (log_one n)
  have h := sum_le_sum (s:=range N) (fun i _ => sum_le_sum (s:=range B)
      (fun j _ => per_level M H K i j))
  apply h.trans
  simp only [sum_add_distrib,← mul_sum] at e ⊢
  linarith only [e,falls_sum M H N B,falls_sum M K N B,special_sum M N B,
    mul_nonneg g hl,mul_nonneg g (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

lemma scale_sum (M : Marked n T P μ) (N : ℕ) :
    ∑ i ∈ range N, ((code (2^i) 0 T).length : ℝ) ≤
      120000000 * mass P μ * (Real.logb 2 (n+2) + N) := by
  let b (i : ℕ) := bound (leaves T (2^i)) (2^i)
  let B := ∑ i ∈ range N, b i
  have one (i : ℕ) (hi : i ∈ range N) :
      ((code (2^i) 0 T).length : ℝ) ≤ 136 * mass P μ +
        17 * ∑ j ∈ range B, ((occupied T (2^i) j).card : ℝ) := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr (code_size T (2^i) 0)
    push_cast at h
    apply h.trans
    apply add_le_add
    · linarith only [leaves_bound M (show 0 < 2^i by positivity)]
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have sub : b i ≤ B := single_le_sum (fun j _ => Nat.zero_le (b j)) hi
      exact sum_le_sum_of_subset_of_nonneg (range_mono sub) fun _ _ _ => by positivity
  apply (sum_le_sum one).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have g : 0 ≤ mass P μ := zero_le_one.trans (mass_pos M).2
  have hl : 0 ≤ Real.logb 2 ((n:ℝ)+2) := zero_le_one.trans (log_one n)
  linarith only [occ_sum M N B,mul_nonneg g hl,
    mul_nonneg g (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

/-- Each scale appears at most four times. The run code is independent of the
length parameter because it records every medium run shorter than 64u. -/
lemma total_size (M : Marked n T P μ) :
    ∑ s ∈ steps n, ((code (2 ^ s.1) ((24 + 6 * s.2) * 2 ^ s.1) T).length : ℝ) ≤
      1440000000 * mass P μ * Real.logb 2 (n+2) := by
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
  let len (i : ℕ) := ((code (2^i) 0 T).length : ℝ)
  have hn : 0 ≤ mass P μ := zero_le_one.trans (mass_pos M).2
  calc
    _ = ∑ s ∈ steps n, len s.1 := rfl
    _ ≤ ∑ s ∈ range N ×ˢ range 4, len s.1 :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _
    _ = 4 * ∑ i ∈ range N, len i := by
      rw [sum_product]
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_sum]
    _ ≤ 4 * (120000000 * mass P μ * (L+N)) :=
      mul_le_mul_of_nonneg_left (scale_sum M N) (by norm_num)
    _ ≤ _ := by
      change _ ≤ 1440000000 * mass P μ * L
      linarith only [mul_le_mul_of_nonneg_left hN hn]

end Attractor.RC
