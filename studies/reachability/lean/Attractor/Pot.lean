import Mathlib
import Attractor.Defs

/-! # Lemmas 4.1 and 4.2 in the form used by both modules -/

open Finset

namespace Attractor

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α]

theorem mass_pos {n : ℕ} {T : ℤ → α} {P : Finset ℤ} {μ : ℤ → ℝ} (hM : Marked n T P μ) :
    P.Nonempty ∧ 1 ≤ mass P μ := by
  classical
  have h := hM.cov 0 1 one_pos
  constructor
  · by_contra hP
    rw [not_nonempty_iff_eq_empty] at hP
    subst hP
    simp at h
    linarith
  · exact h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => (hM.pos p hp).le)

theorem InW.congr {T : ℤ → α} {o : ℤ} {k L : ℕ} {p a b : ℤ} (h : InW T o k L p a)
    (hab : ∀ t : ℕ, t < L → T (a + t) = T (b + t)) : InW T o k L p b := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨b + (c - a), by omega, by omega, fun i hi => ?_⟩
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c - a + i by omega)
  rw [← h3 i hi]
  have h4 := hab t (by omega)
  rw [show b + (c - a) + (i:ℤ) = b + t by omega, show c + (i:ℤ) = a + t by omega]
  exact h4.symm

/-- one start for every word of a given length -/
theorem reps_exist (T : ℤ → α) (L : ℕ) :
    ∃ A : Finset ℤ, ∀ a, ∃ b ∈ A, ∀ t : ℕ, t < L → T (a + t) = T (b + t) := by
  classical
  let w : ℤ → (Fin L → α) := fun a t => T (a + (t:ℕ))
  let pick : (Fin L → α) → ℤ := fun f => if h : ∃ a, w a = f then h.choose else 0
  refine ⟨univ.image pick, fun a => ⟨pick (w a), mem_image_of_mem _ (mem_univ _), fun t ht => ?_⟩⟩
  have h : ∃ b, w b = w a := ⟨a, rfl⟩
  have h2 : w (pick (w a)) = w a := by
    simp only [pick, h, dite_true]
    exact h.choose_spec
  exact (congrFun h2 ⟨t, ht⟩).symm

open Classical in
theorem pot_exists {n : ℕ} {T : ℤ → α} {P : Finset ℤ} {μ : ℤ → ℝ} (hM : Marked n T P μ)
    {o : ℕ → ℤ} {k : ℕ → ℕ} (hdir : IsDirection o k) :
    ∃ (A : ℕ → Finset ℤ) (x : ℕ → ℤ → ℝ),
      (∀ i a, 0 ≤ x i a) ∧
      (∀ i, ∑ a ∈ A i, x i a = mass P μ) ∧
      (∀ i, ∀ p ∈ P, μ p ≤ zpot T o k A x i p ∧ zpot T o k A x i p ≤ mass P μ) ∧
      (∀ i a, ∑ p ∈ P.filter (fun p => InW T (o (2 ^ i)) (k (2 ^ i)) (64 * 2 ^ i) p a),
        μ p / zpot T o k A x i p ≤ 1) ∧
      (∀ N : ℕ, ∑ i ∈ range N, ∑ p ∈ P,
          μ p * max 0 (Real.logb 2 (zpot T o k A x i p / zpot T o k A x (i + 7) p)) ≤
        400 * mass P μ * (Real.logb 2 (n + 2) + N)) := by
  obtain ⟨hP, hG1⟩ := mass_pos hM
  have : Nonempty P := hP.to_subtype
  have hreps := fun i : ℕ => reps_exist T (64 * 2 ^ i)
  choose A hA using hreps
  let m : P → ℝ := fun p => μ p
  have hm : ∀ p, 0 < m p := fun p => hM.pos p p.2
  have hG : mass P μ = ∑ q, m q := (sum_coe_sort P μ).symm
  let R : (i : ℕ) → P → A i → Prop := fun i p a =>
    InW T (o (2 ^ i)) (k (2 ^ i)) (64 * 2 ^ i) (p : ℤ) a
  have hR : ∀ i p, ∃ a, R i p a := by
    intro i p
    have hs := (hdir.short (Nat.one_le_two_pow (n := i))).1
    have h0 : InW T (o (2 ^ i)) (k (2 ^ i)) (64 * 2 ^ i) (p : ℤ) (p + o (2 ^ i)) :=
      ⟨p + o (2 ^ i), le_rfl, by
        have h1 : k (2 ^ i) ≤ 64 * 2 ^ i := by omega
        have h2 : ((k (2 ^ i) : ℕ) : ℤ) ≤ ((64 * 2 ^ i : ℕ) : ℤ) := by exact_mod_cast h1
        linarith, fun _ _ => rfl⟩
    obtain ⟨b, hb, h1⟩ := hA i (p + o (2 ^ i))
    exact ⟨⟨b, hb⟩, h0.congr h1⟩
  have hmas := fun i => master_inequality m hm (R i) (hR i)
  choose x hx0 hxsum hzpos hmaster hlow hup using hmas
  let y : ℕ → ℤ → ℝ := fun i a => if h : a ∈ A i then x i ⟨a, h⟩ else 0
  have hz : ∀ i (p : P), zpot T o k A y i p = z (R i) (x i) p := by
    intro i p
    unfold zpot z
    rw [sum_filter, ← sum_coe_sort (A i)]
    refine sum_congr rfl fun a _ => ?_
    simp [y, R]
  -- windows
  have scale : ∀ i, ∑ p, m p * (z (R (i + 7)) (x (i + 7)) p / z (R i) (x i) p) ≤
      (255 : ℕ) * ∑ q, m q := by
    intro i
    rw [← hxsum (i + 7)]
    have hw := fun (J : A (i + 7)) (s : Fin 255) => hA i ((J : ℤ) + ((s:ℕ) * (32 * 2 ^ i) : ℕ))
    choose win hwin1 hwin2 using hw
    refine scale_change m hm (R i) (R (i + 7)) (x i) (x (i + 7)) (hx0 _) (hzpos i) (hmaster i)
      (fun J s => ⟨win J s, hwin1 J s⟩) ?_
    rintro p J ⟨c, hc1, hc2, hJ⟩
    have hd : 0 < 2 ^ i := by positivity
    have hD : 2 ^ (i + 7) = 128 * 2 ^ i := by ring
    obtain ⟨n1, n2⟩ := hdir.nested (show 2 ^ i ≤ 2 ^ (i + 7) by omega)
    have hs := (hdir.short (Nat.one_le_two_pow (n := i))).1
    obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 n1)
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hc1)
    have hce : q + e + k (2 ^ i) ≤ 64 * (128 * 2 ^ i) := by rw [← hD]; omega
    obtain ⟨s1, s2⟩ := slot_spec hd hs hce
    have hslot : slot (2 ^ i) (q + e) < 255 := by
      unfold slot; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨⟨slot (2 ^ i) (q + e), hslot⟩, ?_⟩
    refine InW.congr (a := (J : ℤ) + (slot (2 ^ i) (q + e) * (32 * 2 ^ i) : ℕ)) ?_
      (hwin2 J ⟨slot (2 ^ i) (q + e), hslot⟩)
    refine ⟨J + q + e, by omega, by omega, fun t ht => ?_⟩
    have h2 := hJ (e + t) (by omega)
    rw [show (J:ℤ) + q + e + t = c + ((e + t : ℕ) : ℤ) by push_cast; omega, h2]
    congr 1
    push_cast
    omega
  refine ⟨A, y, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a
    simp only [y]
    split_ifs
    · exact hx0 i _
    · exact le_rfl
  · intro i
    rw [hG, ← hxsum i, ← sum_coe_sort (A i)]
    exact sum_congr rfl fun a _ => by simp [y]
  · intro i p hp
    rw [hz i ⟨p, hp⟩, hG]
    exact ⟨hlow i ⟨p, hp⟩, hup i ⟨p, hp⟩⟩
  · intro i a
    obtain ⟨b, hb, h1⟩ := hA i a
    refine le_trans (le_of_eq ?_) (hmaster i ⟨b, hb⟩)
    rw [sum_filter, ← sum_coe_sort P]
    refine sum_congr rfl fun p _ => ?_
    have hiff : InW T (o (2 ^ i)) (k (2 ^ i)) (64 * 2 ^ i) (p : ℤ) a ↔ R i p ⟨b, hb⟩ :=
      ⟨fun h => h.congr h1, fun h => InW.congr h fun t ht => (h1 t ht).symm⟩
    rw [hz i p]
    by_cases h : R i p ⟨b, hb⟩
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]
  · intro N
    have tel := telescoping m hm (fun i p => z (R i) (x i) p) hlow hup 7 (255 : ℕ) scale N
    have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hl2' : (0.69:ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have e1 : ∑ i ∈ range N, ∑ p ∈ P,
        μ p * max 0 (Real.logb 2 (zpot T o k A y i p / zpot T o k A y (i + 7) p)) =
        (∑ i ∈ range N, ∑ p, m p * max 0 (Real.log (z (R i) (x i) p / z (R (i + 7)) (x (i + 7)) p)))
          / Real.log 2 := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div, ← sum_coe_sort P]
      refine sum_congr rfl fun p _ => ?_
      rw [hz i p, hz (i + 7) p, Real.logb, ← zero_div (Real.log 2), max_div_div_right hl2.le,
        zero_div, mul_div_assoc]
    rw [e1, div_le_iff₀ hl2]
    refine tel.trans ?_
    rw [← hG]
    have hcard : (Fintype.card P : ℝ) ≤ n + 2 := by
      have h1 : P ⊆ Icc (-1) (n:ℤ) := fun p hp => mem_Icc.2 (hM.range p hp)
      have h2 := card_le_card h1
      rw [Int.card_Icc] at h2
      have h3 : P.card ≤ n + 2 := by omega
      rw [Fintype.card_coe]
      exact_mod_cast h3
    have hcpos : (0:ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
    have h4 := Real.log_le_log hcpos hcard
    have h5 : Real.logb 2 (n + 2) * Real.log 2 = Real.log (n + 2) := by
      unfold Real.logb; field_simp
    have h6 : (0:ℝ) ≤ Real.log (n + 2) := Real.log_nonneg (by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have h7 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    calc mass P μ * ((7:ℕ) * Real.log (Fintype.card P) + (255:ℕ) * N)
        ≤ mass P μ * (400 * (Real.logb 2 (n + 2) * Real.log 2) + 400 * N * Real.log 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [h5]
          push_cast
          nlinarith
      _ = _ := by ring

end Attractor
