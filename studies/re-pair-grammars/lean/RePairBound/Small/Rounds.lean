import RePairBound.AllPowers

/-! Theorem 7 of paper 4: the bounds for every power k with one constant. The recursion uses the last j/(4k) steps in place of half of them. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP.Ex
/-! ### The recursion with the constants written out -/
/-- the main inequality as a property of a sequence `E` -/
def Rec (E : ℕ → ℝ) (R : ℕ) (g h Λ : ℝ) : Prop := ∀ j < R, ∀ u ≤ j, ∀ M : ℕ, 2 ≤ M → ∀ v : ℕ, 0 < v → v ≤ j →
  (M:ℝ) * E j ≤ M * (g * Λ * (12 * u + 156 * M * Λ) * (E (j-v) / v)) + 40 * Λ * h * E u
noncomputable def ct (k : ℕ) : ℝ := 1040 * (576 * (k+1))^(k+1)
lemma ct_ge (k : ℕ) : 599040 * ((k:ℝ)+1) ≤ ct k := by
  have a : (1:ℝ) ≤ 576 * (k+1) := by have : (0:ℝ) ≤ k := by positivity
                                     linarith
  have b := one_le_pow₀ (n := k) a
  unfold ct; rw [pow_succ]
  calc 599040 * ((k:ℝ)+1) = 1040 * (1 * (576 * (k+1))) := by ring
    _ ≤ _ := by gcongr
variable {E : ℕ → ℝ} {R : ℕ} {g h Λ : ℝ}
set_option maxHeartbeats 1000000 in
/-- one round with a constant of order `k ^ k` -/
theorem round (H : Rec E R g h Λ) (E0 : ∀ j, 0 ≤ E j) (g1 : 1 ≤ g) (h1 : 1 ≤ h) (L6 : 6 ≤ Λ) (k : ℕ) {X : ℝ} (X0 : 0 ≤ X) (F : ∀ j < R, (j:ℝ)^k * E j ≤ X) :
    ∀ j < R, (j:ℝ)^(k+1) * E j ≤ ct k * (g^(k+1) * Λ^(k+3) * h * X) := by
  have L1 : (1:ℝ) ≤ Λ := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = k+1 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; have : (0:ℝ) ≤ k := by positivity
                        linarith
  have C1 := ct_ge k
  rw [← hK] at C1
  have eC : ct k = 1040 * (576 * K)^(k+1) := by unfold ct; rw [hK]
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ct k * (g^(k+1) * Λ^(k+3) * h * X) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY, eC]; positivity
  rw [← hY]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have j0 : (0:ℝ) ≤ j := by positivity
    have GL : 36 ≤ g*Λ^2 := by nlinarith
    by_cases c : (j:ℝ) < 9984 * K * (g * Λ^2)
    · have a1 : (j:ℝ) * (j^k * E j) ≤ 9984 * K * (g*Λ^2) * X := mul_le_mul c.le (F j hj) (mul_nonneg (by positivity) (E0 j)) (by positivity)
      have a2 : (1:ℝ) ≤ g^k * (Λ^(k+1) * h) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ g1) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ L1) h1)
      have p : 0 ≤ g*Λ^2 * X := by positivity
      calc _ = (j:ℝ) * (j^k * E j) := by ring
        _ ≤ _ := a1
        _ = 9984 * K * ((g*Λ^2 * X) * 1) := by ring
        _ ≤ ct k * ((g*Λ^2 * X) * (g^k * (Λ^(k+1) * h))) := by
          refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left a2 p) (by positivity) (by rw [eC]; positivity)
        _ = _ := by rw [hY]; ring
    · push Not at c
      have K0 : 0 < K := by linarith
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = j / (4992 * K * (g*Λ^2)) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = j / (384 * K * (g*Λ)) := ⟨_, rfl⟩
      have Z0 : 0 < 4992 * K * (g*Λ^2) := by positivity
      have W0 : 0 < 384 * K * (g*Λ) := by positivity
      have xj : x * (4992 * K * (g*Λ^2)) = j := by rw [hx]; field_simp
      have yj : y * (384 * K * (g*Λ)) = j := by rw [hy]; field_simp
      have g2 : (1:ℝ) ≤ g*Λ := one_le_mul_of_one_le_of_one_le g1 L1
      have GL2 : 384 * K * (g*Λ) ≤ 4992 * K * (g*Λ^2) := by
        have a : g*Λ ≤ g*Λ^2 := by have : 0 ≤ g*Λ := by positivity
                                   nlinarith
        exact mul_le_mul (by linarith) a (by positivity) (by positivity)
      have W1 : 1 ≤ 384 * K * (g*Λ) := by nlinarith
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
      -- the last `j / (4 K)` drops
      have jK : 4 * K ≤ j := by
        have : 4 * K ≤ 9984 * K * (g * Λ^2) := by nlinarith
        linarith
      have j1 : (0:ℝ) < j := by linarith
      obtain ⟨v, hv⟩ : ∃ v, v = ⌈(j:ℝ) / (4*K)⌉₊ := ⟨_, rfl⟩
      have w1 : (j:ℝ) / (4*K) ≤ v := by rw [hv]; exact Nat.le_ceil _
      have w2 : (v:ℝ) < j / (4*K) + 1 := by rw [hv]; exact Nat.ceil_lt_add_one (by positivity)
      have w3 : 1 ≤ (j:ℝ) / (4*K) := by rw [le_div_iff₀ (by positivity)]; linarith
      have w4 : (v:ℝ) ≤ j / (2*K) := by
        have : (j:ℝ) / (2*K) = j / (4*K) + j / (4*K) := by field_simp; ring
        linarith
      have v0 : (0:ℝ) < v := by linarith
      have v0' : 0 < v := by exact_mod_cast v0
      have w5 : (v:ℝ) ≤ j / 2 := w4.trans (div_le_div_of_nonneg_left j0 (by norm_num) (by linarith))
      have vj : v ≤ j := by exact_mod_cast (by linarith : (v:ℝ) ≤ j)
      have sj : ((j - v : ℕ) : ℝ) = j - v := by push_cast [Nat.cast_sub vj]; ring
      have vK : (j:ℝ) ≤ 4 * K * v := by rw [div_le_iff₀ (by positivity)] at w1; linarith
      have bern : (j:ℝ)^(k+1) ≤ 2 * ((j - v : ℕ):ℝ)^(k+1) := by
        have b := one_add_mul_le_pow (a := -((v:ℝ)/j)) (by
          have : (v:ℝ)/j ≤ 1 := by rw [div_le_one j1]; linarith
          linarith) (k+1)
        have b2 : ((k+1 : ℕ):ℝ) * ((v:ℝ)/j) ≤ 1/2 := by
          push_cast; rw [← hK]
          rw [le_div_iff₀ (by positivity)] at w4
          rw [mul_div_assoc', div_le_iff₀ j1]; linarith
        have e : ((j - v : ℕ):ℝ) = j * (1 + -((v:ℝ)/j)) := by rw [sj]; field_simp; ring
        rw [e, mul_pow]
        have p : (0:ℝ) ≤ j^(k+1) := by positivity
        nlinarith
      have s := H j hj u uj M m1 v v0' vj
      have i := ih (j-v) (by omega) (by omega)
      have Fu := F u (by omega)
      have i' : (j:ℝ)^(k+1) * E (j-v) ≤ 2 * Y := by
        calc _ ≤ 2 * ((j - v : ℕ):ℝ)^(k+1) * E (j-v) := mul_le_mul_of_nonneg_right bern (E0 _)
          _ = 2 * (((j - v : ℕ):ℝ)^(k+1) * E (j-v)) := by ring
          _ ≤ _ := by linarith
      have t1 : 4 * (g * Λ * (12 * u + 156 * M * Λ)) * (4 * K) ≤ j := by
        have a1 := mul_le_mul_of_nonneg_right m2 Z0.le; have a2 := mul_le_mul_of_nonneg_right v2 W0.le
        rw [xj] at a1; rw [yj] at a2
        have e : 4 * (g * Λ * (12 * u + 156 * M * Λ)) * (4 * K) = 1/2 * (M * (4992 * K * (g*Λ^2))) + 1/2 * (u * (384 * K * (g*Λ))) := by ring
        rw [e]; linarith
      have t1' : (j:ℝ)^(k+1) * (g * Λ * (12 * u + 156 * M * Λ) * (E (j-v) / v)) ≤ 1/2 * Y := by
        have a : g * Λ * (12 * u + 156 * M * Λ) ≤ v / 4 := by
          refine le_of_mul_le_mul_left (a := 4 * (4 * K)) ?_ (by positivity)
          calc _ = 4 * (g * Λ * (12 * u + 156 * M * Λ)) * (4 * K) := by ring
            _ ≤ _ := t1
            _ ≤ _ := vK
            _ = _ := by ring
        calc _ = g * Λ * (12 * u + 156 * M * Λ) * ((j:ℝ)^(k+1) * E (j-v) / v) := by ring
          _ ≤ v / 4 * (2 * Y / v) := mul_le_mul a (div_le_div_of_nonneg_right i' v0.le) (div_nonneg (mul_nonneg (by positivity) (E0 _)) v0.le) (by positivity)
          _ = _ := by field_simp; ring
      have t2 : 40 * Λ * h * E u * j^(k+1) ≤ M * (1/2 * Y) := by
        have q2 : (j:ℝ) ≤ 3/2 * M * (4992 * K * (g*Λ^2)) := by rw [← xj]; exact mul_le_mul_of_nonneg_right m3 Z0.le
        have q3 : (j:ℝ) ≤ 3/2 * u * (384 * K * (g*Λ)) := by rw [← yj]; exact mul_le_mul_of_nonneg_right v3 W0.le
        have q3' := pow_le_pow_left₀ j0 q3 k
        have q4 := mul_le_mul q2 q3' (by positivity) (by positivity)
        have q0' : 0 ≤ 40 * Λ * h * E u := mul_nonneg (by positivity) (E0 u)
        have q5 := mul_le_mul_of_nonneg_left q4 q0'
        have q6 : 0 ≤ 299520 * K * (576 * K)^k * (M * (g^(k+1) * Λ^(k+3) * h)) := by positivity
        have q7 := mul_le_mul_of_nonneg_left Fu q6
        calc _ = 40 * Λ * h * E u * (j * j^k) := by ring
          _ ≤ _ := q5
          _ = 299520 * K * (576 * K)^k * (M * (g^(k+1) * Λ^(k+3) * h)) * (u^k * E u) := by
              rw [show 3/2 * (u:ℝ) * (384 * K * (g*Λ)) = 576 * K * (g * (Λ * u)) by ring, mul_pow, mul_pow, mul_pow]; ring
          _ ≤ _ := q7
          _ = _ := by rw [hY, eC]; ring
      have s' := mul_le_mul_of_nonneg_right s (show 0 ≤ (j:ℝ)^(k+1) by positivity)
      have : (M:ℝ) * (j^(k+1) * E j) ≤ M * Y := by
        calc (M:ℝ) * ((j:ℝ)^(k+1) * E j) = (M:ℝ) * E j * j^(k+1) := by ring
          _ ≤ _ := s'
          _ = M * (j^(k+1) * (g * Λ * (12 * u + 156 * M * Λ) * (E (j-v) / v))) + 40 * Λ * h * E u * j^(k+1) := by ring
          _ ≤ M * (1/2 * Y) + M * (1/2 * Y) := add_le_add (mul_le_mul_of_nonneg_left t1' M0.le) t2
          _ = _ := by ring
      exact le_of_mul_le_mul_left this M0
/-- the constant after `k` rounds -/
lemma ct_le (k : ℕ) : ct k * (599040 * (k:ℝ))^(k*(k+1)/2) ≤ (599040 * ((k:ℝ)+1))^((k+1)*(k+2)/2) := by
  have a : ct k ≤ (599040 * ((k:ℝ)+1))^(k+1) := by
    unfold ct
    have : (1040:ℝ) ≤ 1040^(k+1) := by
      calc (1040:ℝ) = 1040^1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (1040:ℝ)^(k+1) * (576 * (k+1))^(k+1) := by gcongr
      _ = _ := by rw [← mul_pow]; ring
  have b : (599040 * (k:ℝ))^(k*(k+1)/2) ≤ (599040 * ((k:ℝ)+1))^(k*(k+1)/2) := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc _ ≤ (599040 * ((k:ℝ)+1))^(k+1) * (599040 * ((k:ℝ)+1))^(k*(k+1)/2) := mul_le_mul a b (by positivity) (by positivity)
    _ = _ := by rw [tri1, pow_add _ (k*(k+1)/2) (k+1), mul_comm]
/-- all rounds together: one constant for all `k` -/
theorem rounds (H : Rec E R g h Λ) (E0 : ∀ j, 0 ≤ E j) (g1 : 1 ≤ g) (h1 : 1 ≤ h) (L6 : 6 ≤ Λ) {N : ℝ} (N0 : 0 ≤ N) (F : ∀ j < R, E j ≤ N) (k : ℕ) :
    ∀ j < R, (j:ℝ)^k * E j ≤ N * (599040 * k * (g * Λ))^(k*(k+1)/2) * (Λ^2 * h)^k := by
  induction k with
  | zero => intro j hj; simpa using F j hj
  | succ k ih =>
    intro j hj
    refine (round H E0 g1 h1 L6 k (by positivity) ih j hj).trans ?_
    have c := ct_le k
    have e : ct k * (g^(k+1) * Λ^(k+3) * h * (N * (599040 * k * (g * Λ))^(k*(k+1)/2) * (Λ^2 * h)^k)) = (ct k * (599040 * (k:ℝ))^(k*(k+1)/2)) * (N * (g * Λ)^(k*(k+1)/2 + (k+1)) * (Λ^2 * h)^(k+1)) := by
      rw [mul_pow (599040 * (k:ℝ)), pow_add (g*Λ), mul_pow g Λ (k+1), pow_succ (Λ^2*h) k, pow_add Λ k 3, pow_succ Λ k]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    rw [← tri1, show (599040 * ((k+1 : ℕ):ℝ) * (g * Λ)) = (599040 * ((k:ℝ)+1)) * (g * Λ) by push_cast; ring, mul_pow (599040 * ((k:ℝ)+1))]
    ring
end RP.Ex
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {B : Hier w n G} {h : ℕ} (hB : Deep B h)
include hB in
/-- the main inequality with the score of step `j` -/
lemma real_f (H : Run w n R) {j u M : ℕ} {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (hj : j < R) (hu : u ≤ j) (hM : 2 ≤ M) :
    (M:ℝ) * H.E j ≤ M * (G * Λ * (12 * u + 156 * M * Λ) * H.f j) + 40 * Λ * h * H.E u := by
  have p := prop3 hB H hj hu hM
  have p' : (M:ℝ) * H.E j ≤ M * ((G*2 + G*((Nat.log 2 n.toNat + 1)*768) + G*(6*(Nat.log 2 n.toNat + 6)*(u + (2*M*(Nat.log 2 n.toNat + 1) + 2)))) * (2*H.f j)) + 40*(Nat.log 2 n.toNat + 6)*h*H.E u := by exact_mod_cast p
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
  refine p'.trans ?_
  rw [← hΛ]
  refine add_le_add_left ?_ _
  have e : (M:ℝ) * (G * Λ * (12 * u + 156 * M * Λ) * H.f j) = M * ((G * Λ * (6*u + 78*M*Λ)) * (2*H.f j)) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  rw [hΛ] at c ⊢; exact c
include hB in
lemma rec (H : Run w n R) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) : Ex.Rec (fun j => H.E j) R G h Λ := by
  intro j hj u hu M hM v v0 vj
  have L0 : 0 ≤ Λ := by rw [hΛ]; positivity
  refine (real_f hB H hΛ hj hu hM).trans (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) _)
  have a := H.f_mul (Nat.sub_le j v) hj
  rw [Nat.sub_sub_self vj] at a
  rw [le_div_iff₀ (by exact_mod_cast v0)]
  have a : (v:ℝ) * H.f j ≤ H.E (j-v) := by exact_mod_cast a
  show (H.f j : ℝ) * v ≤ H.E (j-v)
  linarith
/-- **Re-Pair, all powers with one constant.** `S^(k+1) ≤ 6 n (599040 k g L)^(k(k+1)/2) (9 L² h)^k` for every `k`. -/
theorem re_pair_uniform {α : Type*} [DecidableEq α] {s : List α} (s0 : s ≠ []) (g : Grammar α) (hg : g.exp g.start = s) {t : ℕ} {T : List (α ⊕ ℕ)} (hr : RePair s t T) (stop : ∀ u v, cnt u v T ≤ 1)
    {h : ℕ} (hh : ∀ v, g.rk v < h) (k : ℕ) :
    ((2 * t + T.length : ℕ) : ℝ)^(k+1) ≤ 6 * s.length * (599040 * k * (g.size * (Nat.log 2 s.length + 6 : ℝ)))^(k*(k+1)/2) * (9 * (Nat.log 2 s.length + 6 : ℝ)^2 * h)^k := by
  obtain ⟨R, H, B, hB, tot⟩ := out_le s0 g hg hr stop hh
  have hp : 1 ≤ h := by have := hh g.start; omega
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Nat.log 2 s.length + 6 := ⟨_, rfl⟩
  have L6 : 6 ≤ Λ := by have : (0:ℝ) ≤ Nat.log 2 s.length := by positivity
                        linarith
  have g1 : (1:ℝ) ≤ g.size := by exact_mod_cast B.G1
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have n1 : (1:ℝ) ≤ s.length := by exact_mod_cast List.length_pos_iff.2 s0
  have rc := rec hB H hp (Λ := Λ) (by rw [hΛ, Int.toNat_natCast])
  have M := Ex.rounds rc (fun j => by positivity) g1 h1 L6 (N := s.length) (by positivity) (fun j hj => by simpa using E0_le H j hj.le) k
  rw [← hΛ]
  have key : ∀ x : ℝ, 0 ≤ x → 1 ≤ (599040 * (k:ℝ) * (g.size * Λ))^(k*(k+1)/2) := by
    intro x _
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · simp
    · have k1 : (1:ℝ) ≤ k := by exact_mod_cast k0
      exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_mul_of_one_le_of_one_le g1 (by linarith)))
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (599040 * (k:ℝ) * (g.size * Λ))^(k*(k+1)/2) := ⟨_, rfl⟩
  have P1 : 1 ≤ P := by rw [hP]; exact key 0 le_rfl
  rw [← hP] at M ⊢
  have Lh : 1 ≤ Λ^2 * h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) h1
  by_cases c : R ≤ 1
  · have t1 : ((2 * t + T.length : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : 2 * t + T.length ≤ 3)
    have q : (1:ℝ) ≤ (Λ^2 * h)^k := one_le_pow₀ Lh
    calc _ ≤ (3:ℝ)^(k+1) := pow_le_pow_left₀ (by positivity) t1 _
      _ = 3 * 3^k * (1 * 1) * 1 := by rw [pow_succ]; ring
      _ ≤ 6 * 9^k * (s.length * P) * (Λ^2 * h)^k := by
          gcongr
          · norm_num
          · norm_num
      _ = _ := by rw [show 9 * Λ^2 * (h:ℝ) = 9 * (Λ^2 * h) by ring, mul_pow]; ring
  push Not at c
  have S := M (R/2) (by omega)
  have F := H.sum_f (show R/2 ≤ R by omega) le_rfl
  have F2 : R - R/2 ≤ ∑ r ∈ Ico (R/2) R, H.f r := by
    have := card_nsmul_le_sum (Ico (R/2) R) H.f 1 fun i hi => H.pos i (mem_Ico.1 hi).2
    rwa [Nat.card_Ico, smul_eq_mul, mul_one] at this
  have r1 : ((2 * t + T.length : ℕ) : ℝ) ≤ 6 * H.E (R/2) := by exact_mod_cast (by omega : 2 * t + T.length ≤ 6 * H.E (R/2))
  have r2 : ((2 * t + T.length : ℕ) : ℝ) ≤ 9 * ((R/2:ℕ):ℝ) := by exact_mod_cast (by omega : 2 * t + T.length ≤ 9 * (R/2))
  have r3 := pow_le_pow_left₀ (by positivity) r2 k
  have r4 := mul_le_mul r3 r1 (by positivity) (by positivity)
  calc ((2 * t + T.length : ℕ) : ℝ)^(k+1) = ((2 * t + T.length : ℕ) : ℝ)^k * ((2 * t + T.length : ℕ) : ℝ) := by ring
    _ ≤ _ := r4
    _ = 6 * 9^k * (((R/2:ℕ):ℝ)^k * H.E (R/2)) := by rw [mul_pow]; ring
    _ ≤ 6 * 9^k * (s.length * P * (Λ^2 * h)^k) := mul_le_mul_of_nonneg_left S (by positivity)
    _ = _ := by rw [show 9 * Λ^2 * (h:ℝ) = 9 * (Λ^2 * h) by ring, mul_pow]; ring
end RP
