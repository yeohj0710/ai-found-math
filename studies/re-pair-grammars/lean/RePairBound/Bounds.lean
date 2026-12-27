import RePairBound.Phases

/-! The polynomial bounds (section 9). -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ}
lemma E0_le (H : Run w n R) : ∀ j ≤ R, (H.E j : ℝ) ≤ n := by
  intro j hj
  have h2 := H.sum_f (Nat.zero_le j) hj
  have hn := H.n1
  have h3 : H.E 0 ≤ n.toNat := by unfold Run.E; rw [H.C0, Int.card_Icc]; omega
  have : (H.E j : ℤ) ≤ n := by omega
  exact_mod_cast this
lemma half_f (H : Run w n R) {j : ℕ} (hj : j < R) : (j:ℝ) * H.f j ≤ 2 * H.E (j/2) := by
  have h1 := H.f_mul (Nat.div_le_self j 2) hj
  have h2 : j * H.f j ≤ 2 * ((j - j/2) * H.f j) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast h2.trans (Nat.mul_le_mul_left 2 h1)
lemma sqrt_le_mul {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ c^2*b) : √a ≤ c*√b := by
  rw [show c*√b = √(c^2*b) by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc]]; exact Real.sqrt_le_sqrt h
/-- estimate (3) -/
theorem claim1 (H : Run w n R) (B : Hier w n G) : ∀ j < R, √(j:ℝ) * H.E j ≤ 100 * n * √(G:ℝ) := by
  have n0 : (0:ℝ) ≤ n := by have := H.n1; exact_mod_cast (by omega : (0:ℤ) ≤ n)
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast B.G1
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have En := E0_le H j hj.le
    have sG : 0 ≤ √(G:ℝ) := Real.sqrt_nonneg _
    by_cases c : j < 8*G
    · have : √(j:ℝ) ≤ 3*√(G:ℝ) := sqrt_le_mul (by linarith) (by norm_num) (by linarith [show (j:ℝ) < 8*G by exact_mod_cast c])
      calc √(j:ℝ) * H.E j ≤ (3*√(G:ℝ)) * n := by gcongr
        _ ≤ 100 * n * √(G:ℝ) := by nlinarith [mul_nonneg n0 sG]
    push Not at c
    have g0 : 0 < 8*G := by have := B.G1; omega
    obtain ⟨K, hK⟩ : ∃ K, K = Nat.sqrt (j/(8*G)) := ⟨_, rfl⟩
    have k1 : 8*G*(K*K) ≤ j := by
      have := Nat.sqrt_le (j/(8*G)); rw [← hK] at this
      exact (Nat.mul_le_mul_left _ this).trans (Nat.mul_div_le _ _)
    have k2 : 1 ≤ K := by rw [hK]; exact Nat.sqrt_pos.2 (Nat.div_pos c g0)
    have k3 : j < 8*G*((K+1)*(K+1)) := by
      have := Nat.lt_succ_sqrt (j/(8*G)); rw [← hK] at this
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul g0).1 this
    have K1 : (1:ℝ) ≤ K := by exact_mod_cast k2
    have j3 : √(j:ℝ) ≤ (6*K)*√(G:ℝ) := by
      refine sqrt_le_mul (by linarith) (by positivity) ?_
      have : (j:ℝ) < 8*G*((K+1)*(K+1)) := by exact_mod_cast k3
      have : ((K:ℝ)+1)*(K+1) ≤ 4*K^2 := by nlinarith
      nlinarith
    have i2 : √(j:ℝ) ≤ 7/4*√((j/2:ℕ):ℝ) := by
      refine sqrt_le_mul (by positivity) (by norm_num) ?_
      have : j ≤ 3*(j/2) := by omega
      have : (j:ℝ) ≤ 3*((j/2:ℕ):ℝ) := by exact_mod_cast this
      linarith
    have IH := ih (j/2) (by omega) (by omega)
    have F := first (B := B) (H := H) hj k2
    have F' : (K:ℝ) * H.E j ≤ 2 * n + 2 * G * K^3 * H.f j := by exact_mod_cast F
    have hf := half_f H hj
    have k1' : (8:ℝ)*G*(K*K) ≤ j := by exact_mod_cast k1
    have f0 : (0:ℝ) ≤ H.f j := by positivity
    have F2 : (K:ℝ) * H.E j ≤ 2*n + K*(H.E (j/2)/2) := by
      have a : (8:ℝ)*G*(K*K) * H.f j ≤ 2*H.E (j/2) := (mul_le_mul_of_nonneg_right k1' f0).trans hf
      have : 2 * (G:ℝ) * K^3 * H.f j = K*((8:ℝ)*G*(K*K) * H.f j)/4 := by ring
      rw [this] at F'
      have := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ K by linarith)
      linarith
    have sj : 0 ≤ √(j:ℝ) := Real.sqrt_nonneg _
    have F3 := mul_le_mul_of_nonneg_left F2 sj
    have e1 : √(j:ℝ) * H.E (j/2) ≤ 7/4*(100*n*√(G:ℝ)) := by
      calc √(j:ℝ) * H.E (j/2) ≤ (7/4*√((j/2:ℕ):ℝ)) * H.E (j/2) := by gcongr
        _ = 7/4*(√((j/2:ℕ):ℝ) * H.E (j/2)) := by ring
        _ ≤ _ := by gcongr
    have e2 := mul_le_mul_of_nonneg_right j3 n0
    have e3 := mul_le_mul_of_nonneg_left e1 (show (0:ℝ) ≤ K by linarith)
    have : K * (√(j:ℝ) * H.E j) ≤ K * (100 * n * √(G:ℝ)) := by nlinarith [mul_nonneg (mul_nonneg n0 sG) (show (0:ℝ) ≤ K by linarith)]
    exact le_of_mul_le_mul_left this (by linarith)
set_option maxHeartbeats 2000000 in
/-- estimate (1) for one word -/
theorem claim2 (H : Run w n R) (B : Hier w n G) {D : ℕ} (hD : D = Nat.log 2 n.toNat + 1) : ∀ j < R, (j:ℝ) * √(j:ℝ) * H.E j ≤ 50000000 * n * (G^2*√(G:ℝ)) * D^2 := by
  have n0 : (0:ℝ) ≤ n := by have := H.n1; exact_mod_cast (by omega : (0:ℤ) ≤ n)
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast B.G1
  have D1 : (1:ℝ) ≤ D := by rw [hD]; push_cast; have : (0:ℝ) ≤ Nat.log 2 n.toNat := by positivity
                            linarith
  have sG : 0 ≤ √(G:ℝ) := Real.sqrt_nonneg _
  have C1 := claim1 H B
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases c : j < 500000*(G^2*D^2)
    · have : (j:ℝ) ≤ 500000*(G^2*D^2) := by exact_mod_cast c.le
      calc (j:ℝ) * √(j:ℝ) * H.E j = j * (√(j:ℝ) * H.E j) := by ring
        _ ≤ (500000*(G^2*D^2)) * (100 * n * √(G:ℝ)) := by have := C1 j hj; gcongr
        _ = _ := by ring
    push Not at c
    have g1 := B.G1
    have d1 : 1 ≤ D := by omega
    have GD : G*D ≤ G^2*D^2 := by rw [← mul_pow]; exact Nat.le_self_pow (by norm_num) _
    have G2 : G ≤ G*D := Nat.le_mul_of_pos_right _ d1
    have gd0 : 0 < G*D := Nat.mul_pos g1 d1
    obtain ⟨u, hu⟩ : ∃ u, u = j/(256*G) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = j/(512*(G*D)) := ⟨_, rfl⟩
    have u1 : 256*G*u ≤ j := by rw [hu]; exact Nat.mul_div_le _ _
    have u2 : j < 256*G*(u+1) := by rw [hu, mul_comm]; exact (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)
    have m1 : 512*(G*D)*M ≤ j := by rw [hM]; exact Nat.mul_div_le _ _
    have m2 : j < 512*(G*D)*(M+1) := by rw [hM, mul_comm]; exact (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self _)
    have u3 : 1 ≤ u := by rw [hu]; exact Nat.div_pos (by omega) (by omega)
    have m3 : 2 ≤ M := by rw [hM]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have uj : u ≤ j := by rw [hu]; exact Nat.div_le_self _ _
    have P := prop6 H B hj uj m3
    rw [show Nat.log 2 n.toNat + 3 = D+2 by omega, ← hD] at P
    have P' : (M:ℝ) * H.E j ≤ M * ((G*2 + G*((u + G*D*1536 + (2*M*D + 2) + 1)*2) + G*D*1536*G*(D+2)) * (2*H.f j)) + 2 * H.E u := by exact_mod_cast P
    have cR : (500000:ℝ)*(G^2*D^2) ≤ j := by exact_mod_cast c
    have u1R : (256:ℝ)*G*u ≤ j := by exact_mod_cast u1
    have u2R : (j:ℝ) < 256*G*(u+1) := by exact_mod_cast u2
    have m1R : (512:ℝ)*(G*D)*M ≤ j := by exact_mod_cast m1
    have m2R : (j:ℝ) < 512*(G*D)*(M+1) := by exact_mod_cast m2
    have u3R : (1:ℝ) ≤ u := by exact_mod_cast u3
    have m3R : (2:ℝ) ≤ M := by exact_mod_cast m3
    have GG : (G:ℝ) ≤ G^2*D^2 := by exact_mod_cast G2.trans GD
    have GGD : (G:ℝ)^2*D ≤ G^2*D^2 := by have : (0:ℝ) ≤ G^2*D := by positivity
                                         nlinarith
    have f0 : (0:ℝ) ≤ H.f j := by positivity
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = G*2 + G*((u + G*D*1536 + (2*M*D + 2) + 1)*2) + G*D*1536*G*(D+2) := ⟨_, rfl⟩
    have X1 : 32*X ≤ j := by
      have : X = 8*G + 2*(G*u) + 3072*(G^2*D) + 4*(G*D*M) + 1536*(G^2*D^2) + 3072*(G^2*D) := by rw [hX]; ring
      rw [this]; nlinarith
    rw [← hX] at P'
    have hf := half_f H hj
    have P2 : (M:ℝ) * H.E j ≤ M*(H.E (j/2)/8) + 2*H.E u := by
      have a := (mul_le_mul_of_nonneg_right X1 f0).trans hf
      have : X*(2*H.f j) ≤ H.E (j/2)/8 := by linarith
      have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ M by linarith)
      linarith
    have IH := ih (j/2) (by omega) (by omega)
    have i0 : (j:ℝ) ≤ 3*((j/2:ℕ):ℝ) := by exact_mod_cast (by omega : j ≤ 3*(j/2))
    have i2 : √(j:ℝ) ≤ 7/4*√((j/2:ℕ):ℝ) := sqrt_le_mul (by positivity) (by norm_num) (by linarith)
    have sj : 0 ≤ √(j:ℝ) := Real.sqrt_nonneg _
    have jj : (0:ℝ) ≤ j := by positivity
    have Q1 : (j:ℝ) * √(j:ℝ) * H.E (j/2) ≤ 21/4*(50000000 * n * (G^2*√(G:ℝ)) * D^2) := by
      calc (j:ℝ) * √(j:ℝ) * H.E (j/2) ≤ (3*((j/2:ℕ):ℝ)) * (7/4*√((j/2:ℕ):ℝ)) * H.E (j/2) := by gcongr
        _ = 21/4*(((j/2:ℕ):ℝ) * √((j/2:ℕ):ℝ) * H.E (j/2)) := by ring
        _ ≤ _ := by gcongr
    have Q2 : √(j:ℝ) * H.E u ≤ 23*√(G:ℝ)*(100*n*√(G:ℝ)) := by
      have : √(j:ℝ) ≤ (23*√(G:ℝ))*√(u:ℝ) := by
        refine sqrt_le_mul (by positivity) (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
      calc √(j:ℝ) * H.E u ≤ ((23*√(G:ℝ))*√(u:ℝ)) * H.E u := by gcongr
        _ = 23*√(G:ℝ)*(√(u:ℝ) * H.E u) := by ring
        _ ≤ _ := by have := C1 u (by omega); gcongr
    have Q3 : √(j:ℝ) * H.E u ≤ 2300*n*G := by
      have := Real.mul_self_sqrt (show (0:ℝ) ≤ G by linarith)
      calc _ ≤ _ := Q2
        _ = 2300*n*(√(G:ℝ)*√(G:ℝ)) := by ring
        _ = _ := by rw [this]
    have jM : (j:ℝ) ≤ 1024*(G*D)*M := by nlinarith [mul_pos (show (0:ℝ) < G by linarith) (show (0:ℝ) < D by linarith)]
    have Q4 : (j:ℝ)*(√(j:ℝ) * H.E u) ≤ (1024*(G*D)*M) * (2300*n*G) := by gcongr
    have Q5 : (1024*(G*D)*M) * (2300*n*G) ≤ M*(2355200*(n*(G^2*√(G:ℝ))*D^2)) := by
      have s1 : 1 ≤ √(G:ℝ) := Real.one_le_sqrt.2 G1
      have a1 : (G:ℝ)^2*D ≤ G^2*√(G:ℝ)*D^2 := by
        calc (G:ℝ)^2*D = G^2*1*D := by ring
          _ ≤ G^2*√(G:ℝ)*D^2 := by gcongr; nlinarith
      have := mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ M*2355200*n by positivity)
      calc _ = M*2355200*n*((G:ℝ)^2*D) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = n*(G^2*√(G:ℝ))*D^2 := ⟨_, rfl⟩
    have Y0 : 0 ≤ Y := by rw [hY]; positivity
    have g : 50000000 * n * (G^2*√(G:ℝ)) * D^2 = 50000000*Y := by rw [hY]; ring
    rw [g] at Q1 ⊢
    rw [← hY] at Q5
    have Z := mul_le_mul_of_nonneg_left P2 (show 0 ≤ (j:ℝ)*√(j:ℝ) by positivity)
    have Z1 := mul_le_mul_of_nonneg_left Q1 (show (0:ℝ) ≤ M by linarith)
    have : M * ((j:ℝ) * √(j:ℝ) * H.E j) ≤ M * (50000000*Y) := by nlinarith [mul_nonneg (show (0:ℝ) ≤ M by linarith) Y0]
    exact le_of_mul_le_mul_left this (by linarith)
/-- **The number of steps of Re-Pair**, in the model of cuts -/
theorem steps_le (H : Run w n R) (B : Hier w n G) : (R:ℝ) ≤ 4000 * G * (n:ℝ)^(2/5:ℝ) * (Nat.log 2 n.toNat + 1 : ℝ)^(4/5:ℝ) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast H.n1
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast B.G1
  obtain ⟨D, hD⟩ : ∃ D, D = Nat.log 2 n.toNat + 1 := ⟨_, rfl⟩
  have hD' : (Nat.log 2 n.toNat + 1 : ℝ) = D := by rw [hD]; push_cast; ring
  rw [hD']
  have D1 : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  by_cases h : R < 2
  · have : (R:ℝ) ≤ 1 := by exact_mod_cast (by omega : R ≤ 1)
    have a1 := Real.one_le_rpow n1 (show (0:ℝ) ≤ 2/5 by norm_num)
    have a2 := Real.one_le_rpow D1 (show (0:ℝ) ≤ 4/5 by norm_num)
    have : (1:ℝ) ≤ 4000 * G := by linarith
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this a1) a2
    linarith
  push Not at h
  have c := claim2 H B hD (R/2) (by omega)
  have e1 : (R - R/2) ≤ H.E (R/2) := by
    have := H.sum_f (Nat.div_le_self R 2) le_rfl
    have h2 : (R - R/2) * 1 ≤ ∑ r ∈ Ico (R/2) R, H.f r := by
      have := card_nsmul_le_sum (Ico (R/2) R) (fun r => H.f r) 1 fun r hr => H.pos r (mem_Ico.1 hr).2
      rwa [Nat.card_Ico, smul_eq_mul] at this
    omega
  have e2 : (R:ℝ) ≤ 2 * H.E (R/2) := by exact_mod_cast (by omega : R ≤ 2 * H.E (R/2))
  have i0 : (R:ℝ) ≤ 3*((R/2:ℕ):ℝ) := by exact_mod_cast (by omega : R ≤ 3*(R/2))
  have i2 : √(R:ℝ) ≤ 7/4*√((R/2:ℕ):ℝ) := sqrt_le_mul (by positivity) (by norm_num) (by linarith)
  have R0 : (0:ℝ) ≤ R := by positivity
  have key : (R:ℝ)^2*√(R:ℝ) ≤ 525000000 * n * (G^2*√(G:ℝ)) * D^2 := by
    calc (R:ℝ)^2*√(R:ℝ) = R*√(R:ℝ)*R := by ring
      _ ≤ (3*((R/2:ℕ):ℝ))*(7/4*√((R/2:ℕ):ℝ))*(2 * H.E (R/2)) := by gcongr
      _ = 21/2*(((R/2:ℕ):ℝ) * √((R/2:ℕ):ℝ) * H.E (R/2)) := by ring
      _ ≤ 21/2*(50000000 * n * (G^2*√(G:ℝ)) * D^2) := by gcongr
      _ = _ := by ring
  have pw : ∀ x : ℝ, 0 ≤ x → x^2*√x = x^(5/2:ℝ) := by
    intro x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 2, ← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]; norm_num
  rw [pw _ R0, pw _ (by linarith)] at key
  have k2 := Real.rpow_le_rpow (by positivity) key (show (0:ℝ) ≤ 2/5 by norm_num)
  rw [← Real.rpow_mul R0, show (5/2:ℝ)*(2/5) = 1 by norm_num, Real.rpow_one, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by linarith : (0:ℝ) ≤ G), show (5/2:ℝ)*(2/5) = 1 by norm_num, Real.rpow_one, ← Real.rpow_natCast (D:ℝ) 2, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ D),
    show ((2:ℕ):ℝ)*(2/5) = 4/5 by norm_num] at k2
  have cc : (525000000:ℝ)^(2/5:ℝ) ≤ 4000 := by
    rw [show (4000:ℝ) = ((4000:ℝ)^(5/2:ℝ))^(2/5:ℝ) by rw [← Real.rpow_mul (by norm_num)]; norm_num]
    refine Real.rpow_le_rpow (by norm_num) ?_ (by norm_num)
    rw [← pw _ (by norm_num)]
    have : (63:ℝ) ≤ √4000 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  calc (R:ℝ) ≤ _ := k2
    _ ≤ 4000 * (n:ℝ)^(2/5:ℝ) * G * (D:ℝ)^(4/5:ℝ) := by gcongr
    _ = _ := by ring
end RP
