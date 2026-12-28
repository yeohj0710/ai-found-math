import RePairBound.Inequality

/-! The number of steps for the exponent 1/3. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {B : Hier w n G} {h : ℕ} (hB : Deep B h)
include hB in
lemma real_step (H : Run w n R) {j u M : ℕ} {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (hj : j < R) (hu : u ≤ j) (hM : 2 ≤ M) :
    (M:ℝ) * (j * H.E j) ≤ M * (G * Λ * (24 * u + 312 * M * Λ) * H.E (j/2)) + 40 * Λ * h * H.E u * j := by
  have p := prop3 hB H hj hu hM
  have p' : (M:ℝ) * H.E j ≤ M * ((G*2 + G*((Nat.log 2 n.toNat + 1)*768) + G*(6*(Nat.log 2 n.toNat + 6)*(u + (2*M*(Nat.log 2 n.toNat + 1) + 2)))) * (2*H.f j)) + 40*(Nat.log 2 n.toNat + 6)*h*H.E u := by exact_mod_cast p
  have hf := half_f H hj
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Nat.log 2 n.toNat := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  rw [← hD] at p' hΛ
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have G0 : (0:ℝ) ≤ G := by positivity
  have u0 : (0:ℝ) ≤ u := by positivity
  have f0 : (0:ℝ) ≤ H.f j := by positivity
  have j0 : (0:ℝ) ≤ j := by positivity
  have L6 : 6 ≤ Λ := by linarith
  have c : (G:ℝ)*2 + G*((D + 1)*768) + G*(6*(D + 6)*(u + (2*M*(D + 1) + 2))) ≤ G * Λ * (6*u + 78*M*Λ) := by
    have e : (G:ℝ)*2 + G*((D + 1)*768) + G*(6*(D + 6)*(u + (2*M*(D + 1) + 2))) = G * (2 + (D+1)*768 + 6*Λ*(u + (2*M*(D+1)+2))) := by rw [hΛ]; ring
    rw [e, mul_assoc (G:ℝ) Λ]
    refine mul_le_mul_of_nonneg_left ?_ G0
    have a1 : D + 1 = Λ - 5 := by linarith
    rw [a1]
    have a2 : 12 ≤ M*Λ := by nlinarith
    have a3 : 12 * Λ ≤ M*Λ*Λ := by nlinarith
    nlinarith
  have q : (M:ℝ) * H.E j * j ≤ (M * ((G * Λ * (6*u + 78*M*Λ)) * (2*H.f j)) + 40*Λ*h*H.E u) * j := by
    refine mul_le_mul_of_nonneg_right (p'.trans ?_) j0
    rw [← hΛ]
    refine add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) _
    rw [hΛ]; rw [hΛ] at c; exact c
  have X0 : 0 ≤ (M:ℝ) * (G * Λ * (6*u + 78*M*Λ)) * 2 := by positivity
  have := mul_le_mul_of_nonneg_left hf X0
  calc (M:ℝ) * (j * H.E j) = M * H.E j * j := by ring
    _ ≤ _ := q
    _ = (M:ℝ) * (G * Λ * (6*u + 78*M*Λ)) * 2 * (j * H.f j) + 40*Λ*h*H.E u*j := by ring
    _ ≤ (M:ℝ) * (G * Λ * (6*u + 78*M*Λ)) * 2 * (2 * H.E (j/2)) + 40*Λ*h*H.E u*j := by linarith
    _ = _ := by ring
/-- the whole part of a number that is at least two -/
lemma floor_two {x : ℝ} (hx : 2 ≤ x) : 2 ≤ ⌊x⌋₊ ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ x ≤ 3/2 * (⌊x⌋₊ : ℝ) := by
  have h1 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h2 := Nat.floor_le (show 0 ≤ x by linarith)
  have h3 := Nat.lt_floor_add_one x
  have h4 : (2:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  exact ⟨h1, h2, by linarith⟩
include hB in
theorem first3 (H : Run w n R) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) : ∀ j < R, (j:ℝ) * H.E j ≤ 300000 * n * (G * Λ^3 * h) := by
  have L6 : 6 ≤ Λ := by have : (0:ℝ) ≤ Nat.log 2 n.toNat := by positivity
                        linarith
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast B.G1
  have h1' : (1:ℝ) ≤ h := by exact_mod_cast h1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast H.n1
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have En := E0_le H j hj.le
    have E0 : (0:ℝ) ≤ H.E j := by positivity
    have j0 : (0:ℝ) ≤ j := by positivity
    by_cases c : (j:ℝ) < 2496 * (G * Λ^2)
    · have a1 : (j:ℝ) * H.E j ≤ 2496 * (G*Λ^2) * n := mul_le_mul c.le En E0 (by positivity)
      have a2 : (1:ℝ) ≤ Λ * h := by nlinarith
      have a3 : 0 ≤ (n:ℝ) * (G*Λ^2) := by positivity
      calc _ ≤ _ := a1
        _ = 2496 * ((n * (G*Λ^2)) * 1) := by ring
        _ ≤ 300000 * ((n * (G*Λ^2)) * (Λ*h)) := by have := mul_le_mul_of_nonneg_left a2 a3; nlinarith
        _ = _ := by ring
    · push Not at c
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = j / (1248 * (G*Λ^2)) := ⟨_, rfl⟩
      have Y0 : 0 < 1248 * (G*Λ^2) := by positivity
      have xj : x * (1248 * (G*Λ^2)) = j := by rw [hx]; field_simp
      have x2 : 2 ≤ x := by rw [hx, le_div_iff₀ Y0]; linarith
      obtain ⟨m1, m2, m3⟩ := floor_two x2
      obtain ⟨M, hM⟩ : ∃ M, M = ⌊x⌋₊ := ⟨_, rfl⟩
      rw [← hM] at m1 m2 m3
      have s := real_step hB H (u := 0) hΛ hj (Nat.zero_le _) m1
      have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have j2 : 2 ≤ j := by
        have : (2:ℝ) ≤ j := by nlinarith [one_le_mul_of_one_le_of_one_le G1 (show (1:ℝ) ≤ Λ^2 by nlinarith)]
        exact_mod_cast this
      have i := ih (j/2) (by omega) (by omega)
      have jh : (j:ℝ) ≤ 3 * ((j/2 : ℕ):ℝ) := by exact_mod_cast (by omega : j ≤ 3*(j/2))
      have Eh : (0:ℝ) ≤ H.E (j/2) := by positivity
      have En0 := E0_le H 0 (Nat.zero_le _)
      obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 300000 * n * (G * Λ^3 * h) := ⟨_, rfl⟩
      rw [← hA] at i ⊢
      have i' : (j:ℝ) * H.E (j/2) ≤ 3 * A := (mul_le_mul_of_nonneg_right jh Eh).trans (by linarith)
      -- first part
      have t1 : (G:ℝ) * Λ * (24 * (0:ℕ) + 312 * M * Λ) * H.E (j/2) ≤ 3/4 * A := by
        have : (G:ℝ) * Λ * (24 * (0:ℕ) + 312 * M * Λ) = M * (1248 * (G*Λ^2)) / 4 := by push_cast; ring
        rw [this]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m2 Y0.le) Eh
        rw [xj] at this; linarith
      have t2 : 40 * Λ * h * H.E 0 * j ≤ M * (1/4 * A) := by
        have q0 : 0 ≤ 40 * Λ * h * j := by positivity
        have q1 := mul_le_mul_of_nonneg_left En0 q0
        have q2 : (j:ℝ) ≤ 3/2 * M * (1248 * (G*Λ^2)) := by rw [← xj]; exact mul_le_mul_of_nonneg_right m3 Y0.le
        have q3 : 0 ≤ 40 * Λ * h * n := by positivity
        have q4 := mul_le_mul_of_nonneg_left q2 q3
        have q5 : 0 ≤ (M:ℝ) * (n * (G*Λ^3*h)) := by positivity
        calc _ = 40 * Λ * h * j * H.E 0 := by ring
          _ ≤ _ := q1
          _ = 40 * Λ * h * n * j := by ring
          _ ≤ _ := q4
          _ = 74880 * (M * (n * (G*Λ^3*h))) := by ring
          _ ≤ 75000 * (M * (n * (G*Λ^3*h))) := by linarith
          _ = _ := by rw [hA]; ring
      have t3 := mul_le_mul_of_nonneg_left t1 M0.le
      have : (M:ℝ) * (j * H.E j) ≤ M * A := by linarith
      exact le_of_mul_le_mul_left this M0
include hB in
theorem second3 (H : Run w n R) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) : ∀ j < R, (j:ℝ)^2 * H.E j ≤ 500000000000000 * n * (G^3 * Λ^7 * h^2) := by
  have F := first3 hB H h1 hΛ
  have L6 : 6 ≤ Λ := by have : (0:ℝ) ≤ Nat.log 2 n.toNat := by positivity
                        linarith
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast B.G1
  have h1' : (1:ℝ) ≤ h := by exact_mod_cast h1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast H.n1
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have E0 : (0:ℝ) ≤ H.E j := by positivity
    have j0 : (0:ℝ) ≤ j := by positivity
    by_cases c : (j:ℝ) < 19968 * (G * Λ^2)
    · have a1 : (j:ℝ) * (j * H.E j) ≤ 19968 * (G*Λ^2) * (300000 * n * (G * Λ^3 * h)) := mul_le_mul c.le (F j hj) (by positivity) (by positivity)
      have a2 : (1:ℝ) ≤ G * (Λ^2 * h) := one_le_mul_of_one_le_of_one_le G1 (one_le_mul_of_one_le_of_one_le (by nlinarith) h1')
      have a3 : 0 ≤ (n:ℝ) * (G^2*Λ^5*h) := by positivity
      calc _ = (j:ℝ) * (j * H.E j) := by ring
        _ ≤ _ := a1
        _ = 5990400000 * ((n * (G^2*Λ^5*h)) * 1) := by ring
        _ ≤ 5990400000 * ((n * (G^2*Λ^5*h)) * (G * (Λ^2 * h))) := by gcongr
        _ ≤ 500000000000000 * ((n * (G^2*Λ^5*h)) * (G * (Λ^2 * h))) := by gcongr; norm_num
        _ = _ := by ring
    · push Not at c
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = j / (9984 * (G*Λ^2)) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = j / (768 * (G*Λ)) := ⟨_, rfl⟩
      have X0 : 0 < 9984 * (G*Λ^2) := by positivity
      have Y0 : 0 < 768 * (G*Λ) := by positivity
      have xj : x * (9984 * (G*Λ^2)) = j := by rw [hx]; field_simp
      have yj : y * (768 * (G*Λ)) = j := by rw [hy]; field_simp
      have GL : (1:ℝ) ≤ G*Λ := one_le_mul_of_one_le_of_one_le G1 (by linarith)
      have GL2 : G*Λ ≤ G*Λ^2 := by have : 0 ≤ (G:ℝ)*Λ := by positivity
                                   nlinarith
      have x2 : 2 ≤ x := by rw [hx, le_div_iff₀ X0]; linarith
      have y2 : 2 ≤ y := by rw [hy, le_div_iff₀ Y0]; linarith
      obtain ⟨m1, m2, m3⟩ := floor_two x2
      obtain ⟨v1, v2, v3⟩ := floor_two y2
      obtain ⟨M, hM⟩ : ∃ M, M = ⌊x⌋₊ := ⟨_, rfl⟩
      obtain ⟨u, hu⟩ : ∃ u, u = ⌊y⌋₊ := ⟨_, rfl⟩
      rw [← hM] at m1 m2 m3; rw [← hu] at v1 v2 v3
      have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have u0 : (0:ℝ) < u := by exact_mod_cast (by omega : 0 < u)
      have uj : u ≤ j := by
        have : (u:ℝ) ≤ j := by rw [← yj]; nlinarith
        exact_mod_cast this
      have s := real_step hB H hΛ hj uj m1
      have j2 : 2 ≤ j := by omega
      have i := ih (j/2) (by omega) (by omega)
      have jh : (j:ℝ) ≤ 3 * ((j/2 : ℕ):ℝ) := by exact_mod_cast (by omega : j ≤ 3*(j/2))
      have jp : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have Eh : (0:ℝ) ≤ H.E (j/2) := by positivity
      have Fu := F u (by omega)
      obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 500000000000000 * n * (G^3 * Λ^7 * h^2) := ⟨_, rfl⟩
      rw [← hA] at i ⊢
      have jh2 : (j:ℝ)^2 ≤ 9 * ((j/2 : ℕ):ℝ)^2 := by
        have := pow_le_pow_left₀ j0 jh 2; linarith [this, mul_pow (3:ℝ) ((j/2 : ℕ):ℝ) 2]
      have i' : (j:ℝ)^2 * H.E (j/2) ≤ 9 * A := (mul_le_mul_of_nonneg_right jh2 Eh).trans (by linarith)
      have t1 : (G:ℝ) * Λ * (24 * u + 312 * M * Λ) ≤ j/16 := by
        have a1 := mul_le_mul_of_nonneg_right m2 X0.le; have a2 := mul_le_mul_of_nonneg_right v2 Y0.le
        rw [xj] at a1; rw [yj] at a2
        nlinarith
      have t1' : (j:ℝ) * ((G:ℝ) * Λ * (24 * u + 312 * M * Λ) * H.E (j/2)) ≤ 9/16 * A := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t1 Eh) j0
        calc _ ≤ _ := this
          _ = 1/16 * (j^2 * H.E (j/2)) := by ring
          _ ≤ 1/16 * (9*A) := by linarith
          _ = _ := by ring
      have t2 : 40 * Λ * h * H.E u * j * j ≤ M * (7/16 * A) := by
        have q2 : (j:ℝ) ≤ 3/2 * M * (9984 * (G*Λ^2)) := by rw [← xj]; exact mul_le_mul_of_nonneg_right m3 X0.le
        have q3 : (j:ℝ) ≤ 3/2 * u * (768 * (G*Λ)) := by rw [← yj]; exact mul_le_mul_of_nonneg_right v3 Y0.le
        have q4 := mul_le_mul q2 q3 j0 (by positivity)
        have q0 : 0 ≤ 40 * Λ * h * H.E u := by positivity
        have q5 := mul_le_mul_of_nonneg_left q4 q0
        have q6 : 0 ≤ 690094080 * (M * (G^2 * Λ^4 * h)) := by positivity
        have q7 := mul_le_mul_of_nonneg_left Fu q6
        have q8 : 0 ≤ (M:ℝ) * (n * (G^3*Λ^7*h^2)) := by positivity
        calc _ = 40 * Λ * h * H.E u * (j * j) := by ring
          _ ≤ _ := q5
          _ = 690094080 * (M * (G^2 * Λ^4 * h)) * (u * H.E u) := by ring
          _ ≤ _ := q7
          _ = 207028224000000 * (M * (n * (G^3*Λ^7*h^2))) := by ring
          _ ≤ 218750000000000 * (M * (n * (G^3*Λ^7*h^2))) := by linarith
          _ = _ := by rw [hA]; ring
      have t3 := mul_le_mul_of_nonneg_left t1' M0.le
      have s' := mul_le_mul_of_nonneg_right s j0
      have : (M:ℝ) * (j^2 * H.E j) ≤ M * A := by
        calc (M:ℝ) * ((j:ℝ)^2 * H.E j) = (M:ℝ) * (j * H.E j) * j := by ring
          _ ≤ _ := s'
          _ = M * (j * (G * Λ * (24 * u + 312 * M * Λ) * H.E (j/2))) + 40 * Λ * h * H.E u * j * j := by ring
          _ ≤ M * (9/16 * A) + M * (7/16 * A) := add_le_add t3 t2
          _ = _ := by ring
      exact le_of_mul_le_mul_left this M0
include hB in
/-- **the number of steps** -/
theorem steps3 (H : Run w n R) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) : (R:ℝ) ≤ 208100 * G * (n:ℝ)^(1/3:ℝ) * Λ^(7/3:ℝ) * (h:ℝ)^(2/3:ℝ) := by
  have L6 : 6 ≤ Λ := by have : (0:ℝ) ≤ Nat.log 2 n.toNat := by positivity
                        linarith
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast B.G1
  have h1' : (1:ℝ) ≤ h := by exact_mod_cast h1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast H.n1
  have b1 := Real.one_le_rpow n1 (show (0:ℝ) ≤ 1/3 by norm_num)
  have b2 := Real.one_le_rpow (show 1 ≤ Λ by linarith) (show (0:ℝ) ≤ 7/3 by norm_num)
  have b3 := Real.one_le_rpow h1' (show (0:ℝ) ≤ 2/3 by norm_num)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = G * (n:ℝ)^(1/3:ℝ) * Λ^(7/3:ℝ) * (h:ℝ)^(2/3:ℝ) := ⟨_, rfl⟩
  have Z1 : 1 ≤ Z := by rw [hZ]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le G1 b1) b2) b3
  have Z3 : Z^3 = n * (G^3 * Λ^7 * h^2) := by
    have c1 : ((n:ℝ)^(1/3:ℝ))^3 = n := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have c2 : (Λ^(7/3:ℝ))^3 = Λ^7 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have c3 : ((h:ℝ)^(2/3:ℝ))^3 = (h:ℝ)^2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [hZ, mul_pow, mul_pow, mul_pow, c1, c2, c3]; ring
  suffices (R:ℝ) ≤ 208100 * Z by calc _ ≤ _ := this
                                   _ = _ := by rw [hZ]; ring
  by_cases c : R ≤ 1
  · have : (R:ℝ) ≤ 1 := by exact_mod_cast c
    linarith
  push Not at c
  have S := second3 hB H h1 hΛ (R/2) (by omega)
  have F := H.sum_f (show R/2 ≤ R by omega) le_rfl
  have F2 : R - R/2 ≤ ∑ r ∈ Ico (R/2) R, H.f r := by
    have := card_nsmul_le_sum (Ico (R/2) R) H.f 1 fun i hi => H.pos i (mem_Ico.1 hi).2
    rwa [Nat.card_Ico, smul_eq_mul, mul_one] at this
  have r1 : (R:ℝ) ≤ 2 * H.E (R/2) := by exact_mod_cast (by omega : R ≤ 2 * H.E (R/2))
  have r2 : (R:ℝ) ≤ 3 * ((R/2:ℕ):ℝ) := by exact_mod_cast (by omega : R ≤ 3 * (R/2))
  have R0 : (0:ℝ) ≤ R := by positivity
  have r3 := pow_le_pow_left₀ R0 r2 2
  have r4 := mul_le_mul r3 r1 R0 (by positivity)
  have r5 : (R:ℝ)^3 ≤ (208100 * Z)^3 := by
    rw [mul_pow, Z3]
    have q : 0 ≤ (n:ℝ) * (G^3 * Λ^7 * h^2) := by positivity
    calc (R:ℝ)^3 = R^2 * R := by ring
      _ ≤ _ := r4
      _ = 18 * (((R/2:ℕ):ℝ)^2 * H.E (R/2)) := by ring
      _ ≤ 18 * (500000000000000 * n * (G^3 * Λ^7 * h^2)) := by linarith
      _ = 9000000000000000 * (n * (G^3 * Λ^7 * h^2)) := by ring
      _ ≤ 208100^3 * (n * (G^3 * Λ^7 * h^2)) := mul_le_mul_of_nonneg_right (by norm_num) q
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) r5
end RP
