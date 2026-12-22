import Grammar.AlgoSpec2

/-! # The parameters of the program -/

open Classical

namespace Grammar.Parts

theorem sq_le (t : ℕ) : (2 * t + 1) ^ 2 ≤ 9 * 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> norm_num
    · rw [pow_succ 2 t]; nlinarith

/-- `2^(l-1) ≤ n < 2^l` for `l = lgc 2 n` -/
theorem lg_spec {n : ℕ} (hn : 1 ≤ n) : n < 2 ^ lgc 2 n ∧ 2 ^ lgc 2 n ≤ 2 * n := by
  rw [lgc_eq le_rfl hn]
  refine ⟨Nat.lt_pow_succ_log_self (by norm_num) n, ?_⟩
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

theorem pow_J0 {n e : ℕ} (hn : 1 ≤ n) (h : ((3:ℝ) / 2) ^ e ≤ n) : e + 3 ≤ pJ n := by
  by_contra hcon
  unfold pJ at hcon
  have h1 := (lg_spec hn).1
  have h2 : (n:ℝ) < 2 ^ lgc 2 n := by exact_mod_cast h1
  have h3 : (2:ℝ) ^ lgc 2 n ≤ (3 / 2) ^ e := by
    calc (2:ℝ) ^ lgc 2 n ≤ ((3 / 2) ^ 2) ^ lgc 2 n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (3 / 2) ^ (2 * lgc 2 n) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem pow_J {n e : ℕ} (hn : 1 ≤ n) (h : ((3:ℝ) / 2) ^ e ≤ n) : e ≤ pJ n := by
  have := pow_J0 hn h; omega

theorem pow_J' {n e : ℕ} (hn : 1 ≤ n) (h : ((3:ℝ) / 2) ^ e ≤ 9 / 4 * n) : e ≤ pJ n + 1 := by
  by_contra hcon
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
  have : d + 3 ≤ pJ n := pow_J0 hn (by rw [pow_add] at h; linarith)
  omega

theorem pP_eq (cP n : ℕ) : pP cP n = cP * (n + 1) ^ 8 := by unfold pP; ring

theorem cap3 {n cP cM : ℕ} (hn : 1 ≤ n) (hcP : cP = 2 ^ 16 * 2 ^ (cM + 2)) :
    (∀ e ≤ 2 * pJ n, 3 ^ e ≤ pP cP n) ∧ 2 ^ pM cM n ≤ pP cP n ∧ n ≤ pP cP n := by
  obtain ⟨-, h2⟩ := lg_spec hn
  have h3 : (2 ^ lgc 2 n) ^ 8 ≤ (2 * n) ^ 8 := Nat.pow_le_pow_left h2 8
  have hp : n ^ 8 ≤ (n + 1) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have h4 : 1 ≤ 2 ^ (cM + 2) := Nat.one_le_two_pow
  rw [pP_eq, hcP]
  refine ⟨fun e he => ?_, ?_, ?_⟩
  · calc 3 ^ e ≤ 4 ^ e := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 4 ^ (2 * pJ n) := Nat.pow_le_pow_right (by norm_num) he
      _ = 2 ^ 8 * (2 ^ lgc 2 n) ^ 8 := by
        unfold pJ
        rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ 8 * (2 * n) ^ 8 := Nat.mul_le_mul_left _ h3
      _ = 2 ^ 16 * n ^ 8 := by ring
      _ ≤ 2 ^ 16 * (n + 1) ^ 8 := Nat.mul_le_mul_left _ hp
      _ ≤ 2 ^ 16 * 2 ^ (cM + 2) * (n + 1) ^ 8 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h4)
  · have h5 : (2 ^ lgc 2 n) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h2 2
    calc 2 ^ pM cM n = 2 ^ cM * (2 ^ lgc 2 n) ^ 2 := by unfold pM; rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ cM * (2 * n) ^ 2 := Nat.mul_le_mul_left _ h5
      _ = 2 ^ (cM + 2) * n ^ 2 := by ring
      _ ≤ 2 ^ (cM + 2) * (n + 1) ^ 8 := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) 2).trans
          (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ ≤ _ := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
  · calc n ≤ n + 1 := by omega
      _ ≤ (n + 1) ^ 8 := Nat.le_self_pow (by norm_num) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

theorem pW_get {cP cM n r : ℕ} (h : 2 ^ pM cM n ≤ pP cP n) (hr : r ≤ pM cM n) :
    (pW cP cM n).getD r 0 = 2 ^ (pM cM n - r) := by
  unfold pW
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some,
    cpow_eq ((Nat.one_le_two_pow).trans h) (by norm_num), min_eq_left]
  exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h

/-- the constants for the colours -/
theorem weights (C : ℝ) (hC : 0 < C) : ∃ cZ cM : ℕ, ∀ n : ℕ, 1 ≤ n → 1 ≤ pM cM n ∧
    (600 * C + 1) * (3 * (n:ℝ)) < ((cZ * n : ℕ) : ℝ) ∧
    (((cZ * n : ℕ) : ℝ)) * pr (2 * pM cM n) * (600 * (2 * (pM cM n : ℝ) + 1)) ≤ 1 := by
  obtain ⟨cZ, hZ⟩ := exists_nat_gt ((600 * C + 1) * 3)
  set A := cZ * 2400 * 9 with hA
  refine ⟨cZ, 2 * (9 * A), fun n hn => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := lg_spec hn
  have hl : 1 ≤ lgc 2 n := by rw [lgc_eq le_rfl hn]; omega
  set l := lgc 2 n with hld
  set t := 9 * A with ht
  have hM : pM (2 * t) n = 2 * l + 2 * t := rfl
  set M := pM (2 * t) n with hMd
  refine ⟨by omega, ?_, ?_⟩
  · push_cast
    calc (600 * C + 1) * (3 * (n:ℝ)) = (600 * C + 1) * 3 * n := by ring
      _ < cZ * n := mul_lt_mul_of_pos_right hZ (by linarith)
  · have hf1 : hf (2 * M) = M := by unfold hf; omega
    unfold pr
    rw [hf1]
    have key : cZ * n * (2 * (M + 1)) * (600 * (2 * M + 1)) ≤ 2 ^ M := by
      have k1 : M + 1 ≤ (2 * t + 1) * (2 * l + 1) := by rw [hM]; nlinarith
      have k2 : (M + 1) * (2 * M + 1) ≤ 2 * (9 * 2 ^ t * (9 * 2 ^ l)) := by
        calc (M + 1) * (2 * M + 1) ≤ 2 * (M + 1) ^ 2 := by nlinarith
          _ ≤ 2 * ((2 * t + 1) * (2 * l + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k1 2)
          _ = 2 * ((2 * t + 1) ^ 2 * (2 * l + 1) ^ 2) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (sq_le t) (sq_le l))
      have k3 : 9 * A ≤ 2 ^ t := (Nat.lt_two_pow_self (n := t)).le
      calc _ = cZ * 1200 * n * ((M + 1) * (2 * M + 1)) := by ring
        _ ≤ cZ * 1200 * 2 ^ l * (2 * (9 * 2 ^ t * (9 * 2 ^ l))) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1.le) k2
        _ = (9 * A) * 2 ^ t * (2 ^ l * 2 ^ l) := by rw [hA]; ring
        _ ≤ 2 ^ t * 2 ^ t * (2 ^ l * 2 ^ l) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ k3)
        _ = 2 ^ M := by rw [hM, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have key' : ((cZ * n : ℕ) : ℝ) * (2 * ((M:ℝ) + 1)) * (600 * (2 * M + 1)) ≤ 2 ^ M := by exact_mod_cast key
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one (by positivity)]
    exact key'

/-- the number of stages -/
theorem vB_spec {P n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) (hP : ∀ e ≤ 2 * pJ n, 3 ^ e ≤ P) :
    (∀ v, (((3:ℝ) / 2) ^ b) ^ v ≤ n ↔ v ≤ vB P (pJ n) n b) ∧ b * vB P (pJ n) n b ≤ pJ n := by
  have hB := two_le_B hb
  set B := ((3:ℝ) / 2) ^ b with hBd
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨V, V1, V2⟩ := exists_nat_pow_near hn' (show 1 < B by linarith)
  have hV : ∀ v, B ^ v ≤ n ↔ v ≤ V := by
    intro v
    constructor
    · intro h; by_contra hcon
      have := pow_le_pow_right₀ (show 1 ≤ B by linarith) (show V + 1 ≤ v by omega); linarith
    · exact fun h => (pow_le_pow_right₀ (show 1 ≤ B by linarith) h).trans V1
  have hbV : b * V ≤ pJ n := pow_J hn (by rw [pow_mul]; exact V1)
  have hVJ : V ≤ pJ n := (Nat.le_mul_of_pos_left _ (by omega)).trans hbV
  have e : vB P (pJ n) n b = V := by
    refine cnt_eq hVJ fun v _ => ?_
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    have h1 : 1 ≤ P := (Nat.one_le_pow _ _ (by norm_num)).trans (hP 0 (by omega))
    have eqv : b * (v + 1) ≤ pJ n → (cpow P 3 (b * (v + 1)) ≤ n * cpow P 2 (b * (v + 1)) ↔ B ^ (v + 1) ≤ n) := by
      intro h
      have h3 := hP (b * (v + 1)) (by omega)
      have h2 : 2 ^ (b * (v + 1)) ≤ 3 ^ (b * (v + 1)) := Nat.pow_le_pow_left (by norm_num) _
      rw [cpow_eq h1 (by norm_num), cpow_eq h1 (by norm_num), min_eq_left h3, min_eq_left (h2.trans h3), hBd, ← pow_mul,
        div_pow, div_le_iff₀ (by positivity)]
      exact_mod_cast Iff.rfl
    constructor
    · rintro ⟨h2, h3⟩
      have := (hV (v + 1)).1 ((eqv h2).1 h3); omega
    · intro h
      have h2 := (Nat.mul_le_mul_left b h).trans hbV
      exact ⟨h2, (eqv h2).2 ((hV (v + 1)).2 h)⟩
  rw [e]; exact ⟨hV, hbV⟩

theorem kB_spec {P e : ℕ} (hP : 3 ^ e ≤ P) : kB P e = 3 ^ e / 2 ^ e + 1 := by
  have : kB P e = uB P e + 1 := rfl
  rw [this, uB_eq hP]

theorem fl_bounds (e : ℕ) : ((3:ℝ) / 2) ^ e ≤ ((3 ^ e / 2 ^ e + 1 : ℕ) : ℝ) ∧
    ((3 ^ e / 2 ^ e + 1 : ℕ) : ℝ) ≤ 2 * ((3:ℝ) / 2) ^ e := by
  rw [← floor_pow]
  have h1 := (Nat.lt_floor_add_one (((3:ℝ) / 2) ^ e)).le
  have h2 := Nat.floor_le (show (0:ℝ) ≤ (3 / 2) ^ e by positivity)
  have h3 : (1:ℝ) ≤ (3 / 2) ^ e := one_le_pow₀ (by norm_num)
  push_cast
  exact ⟨h1, by linarith⟩

end Grammar.Parts
