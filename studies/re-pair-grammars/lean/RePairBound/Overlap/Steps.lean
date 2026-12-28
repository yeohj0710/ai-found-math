import RePairBound.Overlap.Inequality

/-! The number of steps for every power. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP.Ov
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {B : Hier w n G} {h : ℕ} (hB : Deep B h)
lemma E0_le (H : Run w n R) : ∀ j ≤ R, (H.E j : ℝ) ≤ n := by
  intro j hj
  have h2 := H.sum_f (Nat.zero_le j) hj
  have hn := H.n1
  have h3 : H.E 0 ≤ n.toNat := by unfold Run.E; rw [H.C0, Int.card_Icc]; omega
  have : (H.E j : ℤ) ≤ n := by omega
  exact_mod_cast this
include hB in
lemma real_step (H : Run w n R) {j u M : ℕ} {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (hj : j < R) (hu : u ≤ j) (hM : 2 ≤ M) :
    (M:ℝ) * (j * H.E j) ≤ M * (G * Λ^2 * (24 * u + 192 * M * Λ) * H.E (j/2)) + 20 * Λ * h * H.E u * j := by
  have p := prop3 hB H hj hu hM
  have p' : (M:ℝ) * H.E j ≤ M * ((G*2 + G*((Nat.log 2 n.toNat + 1)*768) + G*(3*((Nat.log 2 n.toNat + 3)*(Nat.log 2 n.toNat + 6))*(u + (2*M*(Nat.log 2 n.toNat + 1) + 2)))) * (2*H.f j)) + 20*(Nat.log 2 n.toNat + 6)*h*H.E u := by exact_mod_cast p
  have hf : (j:ℝ) * H.f j ≤ 4 * H.E (j/2) := by exact_mod_cast H.q_mul hj
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Nat.log 2 n.toNat := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  rw [← hD] at p' hΛ
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have G0 : (0:ℝ) ≤ G := by positivity
  have u0 : (0:ℝ) ≤ u := by positivity
  have f0 : (0:ℝ) ≤ H.f j := by positivity
  have j0 : (0:ℝ) ≤ j := by positivity
  have L6 : 6 ≤ Λ := by linarith
  have c : (G:ℝ)*2 + G*((D + 1)*768) + G*(3*((D + 3)*(D + 6))*(u + (2*M*(D + 1) + 2))) ≤ G * Λ^2 * (3*u + 24*M*Λ) := by
    have e : (G:ℝ)*2 + G*((D + 1)*768) + G*(3*((D + 3)*(D + 6))*(u + (2*M*(D + 1) + 2))) = G * (2 + (D+1)*768 + 3*((D+3)*Λ)*(u + (2*M*(D+1)+2))) := by rw [hΛ]; ring
    rw [e, mul_assoc (G:ℝ) (Λ^2)]
    refine mul_le_mul_of_nonneg_left ?_ G0
    have a1 : D = Λ - 6 := by linarith
    have a2 : 3*((D+3)*Λ)*(u + (2*M*(D+1)+2)) ≤ 3*Λ^2*(u + 2*M*Λ) := by
      have b1 : (D+3)*Λ ≤ Λ^2 := by rw [a1]; nlinarith
      have b2 : (u:ℝ) + (2*M*(D+1)+2) ≤ u + 2*M*Λ := by rw [a1]; nlinarith
      exact mul_le_mul (by linarith) b2 (by positivity) (by positivity)
    have a3 : 2 + (D+1)*768 ≤ 18*(M*Λ^3) := by
      have b3 : 36*Λ ≤ Λ^3 := by nlinarith [mul_nonneg (show 0 ≤ Λ - 6 by linarith) (show 0 ≤ Λ + 6 by linarith), sq_nonneg Λ, mul_nonneg (mul_nonneg (show 0 ≤ Λ - 6 by linarith) (show 0 ≤ Λ + 6 by linarith)) (show 0 ≤ Λ by linarith)]
      have b4 : 2*Λ^3 ≤ M*Λ^3 := mul_le_mul_of_nonneg_right M2 (by positivity)
      rw [a1]; linarith
    calc _ ≤ 18*(M*Λ^3) + 3*Λ^2*(u + 2*M*Λ) := add_le_add a3 a2
      _ = _ := by ring
  have q : (M:ℝ) * H.E j * j ≤ (M * ((G * Λ^2 * (3*u + 24*M*Λ)) * (2*H.f j)) + 20*Λ*h*H.E u) * j := by
    refine mul_le_mul_of_nonneg_right (p'.trans ?_) j0
    rw [← hΛ]
    refine add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) _
    rw [hΛ]; rw [hΛ] at c; exact c
  have X0 : 0 ≤ (M:ℝ) * (G * Λ^2 * (3*u + 24*M*Λ)) * 2 := by positivity
  have := mul_le_mul_of_nonneg_left hf X0
  calc (M:ℝ) * (j * H.E j) = M * H.E j * j := by ring
    _ ≤ _ := q
    _ = (M:ℝ) * (G * Λ^2 * (3*u + 24*M*Λ)) * 2 * (j * H.f j) + 20*Λ*h*H.E u*j := by ring
    _ ≤ (M:ℝ) * (G * Λ^2 * (3*u + 24*M*Λ)) * 2 * (4 * H.E (j/2)) + 20*Λ*h*H.E u*j := by linarith
    _ = _ := by ring
/-- constants of one round -/
def cst (k : ℕ) : ℝ := 138240 * 3^k * (432 * 3^k)^k
lemma cst_pos (k : ℕ) : 4608 * 3^k ≤ cst k := by
  unfold cst
  have a : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  have b : (1:ℝ) ≤ (432 * 3^k)^k := one_le_pow₀ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 138240 * 3^k by positivity)]
include hB in
/-- one round: a bound with `j ^ k` gives one with `j ^ (k+1)` -/
theorem round (H : Run w n R) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (k : ℕ) {X : ℝ} (X0 : 0 ≤ X) (F : ∀ j < R, (j:ℝ)^k * H.E j ≤ X) :
    ∀ j < R, (j:ℝ)^(k+1) * H.E j ≤ cst k * (G^(k+1) * Λ^(2*k+4) * h * X) := by
  have L6 : 6 ≤ Λ := by have : (0:ℝ) ≤ Nat.log 2 n.toNat := by positivity
                        linarith
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast B.G1
  have h1' : (1:ℝ) ≤ h := by exact_mod_cast h1
  have L1 : (1:ℝ) ≤ Λ := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 3^k := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by rw [hq]; exact one_le_pow₀ (by norm_num)
  have C1 := cst_pos k
  rw [← hq] at C1
  have eC : cst k = 138240 * q * (432 * q)^k := by unfold cst; rw [hq]
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = cst k * (G^(k+1) * Λ^(2*k+4) * h * X) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY, eC]; positivity
  rw [← hY]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have E0 : (0:ℝ) ≤ H.E j := by positivity
    have j0 : (0:ℝ) ≤ j := by positivity
    by_cases c : (j:ℝ) < 4608 * q * (G * Λ^3)
    · have a1 : (j:ℝ) * (j^k * H.E j) ≤ 4608 * q * (G*Λ^3) * X := mul_le_mul c.le (F j hj) (by positivity) (by positivity)
      have a2 : (1:ℝ) ≤ G^k * (Λ^(2*k+1) * h) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G1) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ L1) h1')
      calc _ = (j:ℝ) * (j^k * H.E j) := by ring
        _ ≤ _ := a1
        _ = 4608 * q * ((G*Λ^3 * X) * 1) := by ring
        _ ≤ 4608 * q * ((G*Λ^3 * X) * (G^k * (Λ^(2*k+1) * h))) := by gcongr
        _ ≤ cst k * ((G*Λ^3 * X) * (G^k * (Λ^(2*k+1) * h))) := by gcongr
        _ = _ := by rw [hY]; ring
    · push Not at c
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = j / (2304 * q * (G*Λ^3)) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = j / (288 * q * (G*Λ^2)) := ⟨_, rfl⟩
      have q0 : 0 < q := by linarith
      have Z0 : 0 < 2304 * q * (G*Λ^3) := by positivity
      have W0 : 0 < 288 * q * (G*Λ^2) := by positivity
      have xj : x * (2304 * q * (G*Λ^3)) = j := by rw [hx]; field_simp
      have yj : y * (288 * q * (G*Λ^2)) = j := by rw [hy]; field_simp
      have GL : (1:ℝ) ≤ G*Λ^2 := one_le_mul_of_one_le_of_one_le G1 (one_le_pow₀ L1)
      have GL2 : 288 * q * (G*Λ^2) ≤ 2304 * q * (G*Λ^3) := by
        have a : (G:ℝ)*Λ^2 ≤ G*Λ^3 := by have : 0 ≤ (G:ℝ)*Λ^2 := by positivity
                                         nlinarith
        exact mul_le_mul (by linarith) a (by positivity) (by positivity)
      have W1 : 1 ≤ 288 * q * (G*Λ^2) := by nlinarith
      have x2 : 2 ≤ x := by rw [hx, le_div_iff₀ Z0]; linarith
      have y2 : 2 ≤ y := by rw [hy, le_div_iff₀ W0]; linarith
      obtain ⟨m1, m2, m3⟩ := floor_two x2
      obtain ⟨v1, v2, v3⟩ := floor_two y2
      obtain ⟨M, hM⟩ : ∃ M, M = ⌊x⌋₊ := ⟨_, rfl⟩
      obtain ⟨u, hu⟩ : ∃ u, u = ⌊y⌋₊ := ⟨_, rfl⟩
      rw [← hM] at m1 m2 m3; rw [← hu] at v1 v2 v3
      have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have uj : u ≤ j := by
        have : (u:ℝ) ≤ j := by rw [← yj]; nlinarith
        exact_mod_cast this
      have s := real_step hB H hΛ hj uj m1
      have i := ih (j/2) (by omega) (by omega)
      have jh : (j:ℝ) ≤ 3 * ((j/2 : ℕ):ℝ) := by exact_mod_cast (by omega : j ≤ 3*(j/2))
      have Eh : (0:ℝ) ≤ H.E (j/2) := by positivity
      have Fu := F u (by omega)
      have jh2 : (j:ℝ)^(k+1) ≤ 3 * q * ((j/2 : ℕ):ℝ)^(k+1) := by
        have := pow_le_pow_left₀ j0 jh (k+1)
        rwa [mul_pow, pow_succ (3:ℝ) k, ← hq, mul_comm q 3] at this
      have i' : (j:ℝ)^(k+1) * H.E (j/2) ≤ 3 * q * Y := by
        calc _ ≤ 3 * q * ((j/2 : ℕ):ℝ)^(k+1) * H.E (j/2) := mul_le_mul_of_nonneg_right jh2 Eh
          _ = 3 * q * (((j/2 : ℕ):ℝ)^(k+1) * H.E (j/2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left i (by positivity)
      have t1 : 6 * q * ((G:ℝ) * Λ^2 * (24 * u + 192 * M * Λ)) ≤ j := by
        have a1 := mul_le_mul_of_nonneg_right m2 Z0.le; have a2 := mul_le_mul_of_nonneg_right v2 W0.le
        rw [xj] at a1; rw [yj] at a2
        nlinarith
      have t1' : (j:ℝ)^k * ((G:ℝ) * Λ^2 * (24 * u + 192 * M * Λ) * H.E (j/2)) ≤ 1/2 * Y := by
        have p : 0 ≤ (j:ℝ)^k * H.E (j/2) := by positivity
        have := mul_le_mul_of_nonneg_left t1 p
        refine le_of_mul_le_mul_left (a := 6*q) ?_ (by positivity)
        calc _ = (j:ℝ)^k * H.E (j/2) * (6 * q * ((G:ℝ) * Λ^2 * (24 * u + 192 * M * Λ))) := by ring
          _ ≤ _ := this
          _ = (j:ℝ)^(k+1) * H.E (j/2) := by ring
          _ ≤ _ := i'
          _ = _ := by ring
      have t2 : 20 * Λ * h * H.E u * j * j^k ≤ M * (1/2 * Y) := by
        have q2 : (j:ℝ) ≤ 3/2 * M * (2304 * q * (G*Λ^3)) := by rw [← xj]; exact mul_le_mul_of_nonneg_right m3 Z0.le
        have q3 : (j:ℝ) ≤ 3/2 * u * (288 * q * (G*Λ^2)) := by rw [← yj]; exact mul_le_mul_of_nonneg_right v3 W0.le
        have q3' := pow_le_pow_left₀ j0 q3 k
        have q4 := mul_le_mul q2 q3' (by positivity) (by positivity)
        have q0' : 0 ≤ 20 * Λ * h * H.E u := by positivity
        have q5 := mul_le_mul_of_nonneg_left q4 q0'
        have q6 : 0 ≤ 69120 * q * (432 * q)^k * (M * (G^(k+1) * Λ^(2*k+4) * h)) := by positivity
        have q7 := mul_le_mul_of_nonneg_left Fu q6
        calc _ = 20 * Λ * h * H.E u * (j * j^k) := by ring
          _ ≤ _ := q5
          _ = 69120 * q * (432 * q)^k * (M * (G^(k+1) * Λ^(2*k+4) * h)) * (u^k * H.E u) := by
              rw [show 3/2 * (u:ℝ) * (288 * q * (G*Λ^2)) = 432 * q * (G * (Λ^2 * u)) by ring, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
          _ ≤ _ := q7
          _ = _ := by rw [hY, eC]; ring
      have t3 := mul_le_mul_of_nonneg_left t1' M0.le
      have s' := mul_le_mul_of_nonneg_right s (show 0 ≤ (j:ℝ)^k by positivity)
      have : (M:ℝ) * (j^(k+1) * H.E j) ≤ M * Y := by
        calc (M:ℝ) * ((j:ℝ)^(k+1) * H.E j) = (M:ℝ) * (j * H.E j) * j^k := by ring
          _ ≤ _ := s'
          _ = M * (j^k * (G * Λ^2 * (24 * u + 192 * M * Λ) * H.E (j/2))) + 20 * Λ * h * H.E u * j * j^k := by ring
          _ ≤ M * (1/2 * Y) + M * (1/2 * Y) := add_le_add t3 t2
          _ = _ := by ring
      exact le_of_mul_le_mul_left this M0
/-- product of the constants of the first `k` rounds -/
def csts : ℕ → ℝ
  | 0 => 1
  | k+1 => cst k * csts k
lemma csts_pos : ∀ k, 1 ≤ csts k
  | 0 => le_rfl
  | k+1 => one_le_mul_of_one_le_of_one_le ((show (1:ℝ) ≤ 4608 * 3^k by have : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
                                                                       linarith).trans (cst_pos k)) (csts_pos k)
include hB in
theorem rounds (H : Run w n R) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (k : ℕ) :
    ∀ j < R, (j:ℝ)^k * H.E j ≤ csts k * (n * G^(k*(k+1)/2) * Λ^(k*(k+3)) * h^k) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast H.n1
  have L0 : 0 ≤ Λ := by rw [hΛ]; positivity
  induction k with
  | zero => intro j hj; simpa [csts] using E0_le H j hj.le
  | succ k ih =>
    have c := csts_pos k
    intro j hj
    refine (round hB H h1 hΛ k (by positivity) ih j hj).trans_eq ?_
    rw [tri1, show (k+1)*(k+1+3) = k*(k+3) + (2*k+4) by ring, pow_add (G:ℝ), pow_add Λ, csts, pow_succ (h:ℝ)]; ring
include hB in
/-- the number of steps, for every `k` -/
theorem steps_all (H : Run w n R) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (k : ℕ) :
    (R:ℝ)^(k+1) ≤ 2 * 3^k * csts k * (n * G^(k*(k+1)/2) * Λ^(k*(k+3)) * h^k) := by
  have L6 : 6 ≤ Λ := by have : (0:ℝ) ≤ Nat.log 2 n.toNat := by positivity
                        linarith
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast B.G1
  have h1' : (1:ℝ) ≤ h := by exact_mod_cast h1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast H.n1
  have c1 := csts_pos k
  have q1 : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = csts k * (n * G^(k*(k+1)/2) * Λ^(k*(k+3)) * h^k) := ⟨_, rfl⟩
  have Z1 : 1 ≤ Z := by
    rw [hZ]; exact one_le_mul_of_one_le_of_one_le c1 (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le n1 (one_le_pow₀ G1)) (one_le_pow₀ (by linarith))) (one_le_pow₀ h1'))
  rw [mul_assoc, ← hZ]
  by_cases c : R ≤ 1
  · have : (R:ℝ)^(k+1) ≤ 1 := pow_le_one₀ (by positivity) (by exact_mod_cast c)
    nlinarith
  push Not at c
  have S := rounds hB H h1 hΛ k (R/2) (by omega)
  rw [← hZ] at S
  have F := H.sum_f (show R/2 ≤ R by omega) le_rfl
  have F2 : R - R/2 ≤ ∑ r ∈ Ico (R/2) R, H.f r := by
    have := card_nsmul_le_sum (Ico (R/2) R) H.f 1 fun i hi => H.pos i (mem_Ico.1 hi).2
    rwa [Nat.card_Ico, smul_eq_mul, mul_one] at this
  have r1 : (R:ℝ) ≤ 2 * H.E (R/2) := by exact_mod_cast (by omega : R ≤ 2 * H.E (R/2))
  have r2 : (R:ℝ) ≤ 3 * ((R/2:ℕ):ℝ) := by exact_mod_cast (by omega : R ≤ 3 * (R/2))
  have R0 : (0:ℝ) ≤ R := by positivity
  have r3 := pow_le_pow_left₀ R0 r2 k
  have r4 := mul_le_mul r3 r1 R0 (by positivity)
  calc (R:ℝ)^(k+1) = R^k * R := by ring
    _ ≤ _ := r4
    _ = 2 * 3^k * (((R/2:ℕ):ℝ)^k * H.E (R/2)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left S (by positivity)
end RP.Ov
