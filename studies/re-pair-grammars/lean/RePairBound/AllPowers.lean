import RePairBound.Third

/-! The same method for every power. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {B : Hier w n G} {h : ℕ} (hB : Deep B h)
/-- constants of one round -/
def cst (k : ℕ) : ℝ := 449280 * 3^k * (432 * 3^k)^k
lemma cst_pos (k : ℕ) : 7488 * 3^k ≤ cst k := by
  unfold cst
  have a : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  have b : (1:ℝ) ≤ (432 * 3^k)^k := one_le_pow₀ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 449280 * 3^k by positivity)]
include hB in
/-- one round: a bound with `j ^ k` gives one with `j ^ (k+1)` -/
theorem round (H : Run w n R) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (k : ℕ) {X : ℝ} (X0 : 0 ≤ X) (F : ∀ j < R, (j:ℝ)^k * H.E j ≤ X) :
    ∀ j < R, (j:ℝ)^(k+1) * H.E j ≤ cst k * (G^(k+1) * Λ^(k+3) * h * X) := by
  have L6 : 6 ≤ Λ := by have : (0:ℝ) ≤ Nat.log 2 n.toNat := by positivity
                        linarith
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast B.G1
  have h1' : (1:ℝ) ≤ h := by exact_mod_cast h1
  have L1 : (1:ℝ) ≤ Λ := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 3^k := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by rw [hq]; exact one_le_pow₀ (by norm_num)
  have C1 := cst_pos k
  rw [← hq] at C1
  have eC : cst k = 449280 * q * (432 * q)^k := by unfold cst; rw [hq]
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = cst k * (G^(k+1) * Λ^(k+3) * h * X) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY, eC]; positivity
  rw [← hY]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have E0 : (0:ℝ) ≤ H.E j := by positivity
    have j0 : (0:ℝ) ≤ j := by positivity
    by_cases c : (j:ℝ) < 7488 * q * (G * Λ^2)
    · have a1 : (j:ℝ) * (j^k * H.E j) ≤ 7488 * q * (G*Λ^2) * X := mul_le_mul c.le (F j hj) (by positivity) (by positivity)
      have a2 : (1:ℝ) ≤ G^k * (Λ^(k+1) * h) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G1) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ L1) h1')
      calc _ = (j:ℝ) * (j^k * H.E j) := by ring
        _ ≤ _ := a1
        _ = 7488 * q * ((G*Λ^2 * X) * 1) := by ring
        _ ≤ 7488 * q * ((G*Λ^2 * X) * (G^k * (Λ^(k+1) * h))) := by gcongr
        _ ≤ cst k * ((G*Λ^2 * X) * (G^k * (Λ^(k+1) * h))) := by gcongr
        _ = _ := by rw [hY]; ring
    · push Not at c
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = j / (3744 * q * (G*Λ^2)) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = j / (288 * q * (G*Λ)) := ⟨_, rfl⟩
      have q0 : 0 < q := by linarith
      have Z0 : 0 < 3744 * q * (G*Λ^2) := by positivity
      have W0 : 0 < 288 * q * (G*Λ) := by positivity
      have xj : x * (3744 * q * (G*Λ^2)) = j := by rw [hx]; field_simp
      have yj : y * (288 * q * (G*Λ)) = j := by rw [hy]; field_simp
      have GL : (1:ℝ) ≤ G*Λ := one_le_mul_of_one_le_of_one_le G1 L1
      have GL2 : 288 * q * (G*Λ) ≤ 3744 * q * (G*Λ^2) := by
        have a : (G:ℝ)*Λ ≤ G*Λ^2 := by have : 0 ≤ (G:ℝ)*Λ := by positivity
                                       nlinarith
        exact mul_le_mul (by linarith) a (by positivity) (by positivity)
      have W1 : 1 ≤ 288 * q * (G*Λ) := by nlinarith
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
      have t1 : 6 * q * ((G:ℝ) * Λ * (24 * u + 312 * M * Λ)) ≤ j := by
        have a1 := mul_le_mul_of_nonneg_right m2 Z0.le; have a2 := mul_le_mul_of_nonneg_right v2 W0.le
        rw [xj] at a1; rw [yj] at a2
        nlinarith
      have t1' : (j:ℝ)^k * ((G:ℝ) * Λ * (24 * u + 312 * M * Λ) * H.E (j/2)) ≤ 1/2 * Y := by
        have p : 0 ≤ (j:ℝ)^k * H.E (j/2) := by positivity
        have := mul_le_mul_of_nonneg_left t1 p
        refine le_of_mul_le_mul_left (a := 6*q) ?_ (by positivity)
        calc _ = (j:ℝ)^k * H.E (j/2) * (6 * q * ((G:ℝ) * Λ * (24 * u + 312 * M * Λ))) := by ring
          _ ≤ _ := this
          _ = (j:ℝ)^(k+1) * H.E (j/2) := by ring
          _ ≤ _ := i'
          _ = _ := by ring
      have t2 : 40 * Λ * h * H.E u * j * j^k ≤ M * (1/2 * Y) := by
        have q2 : (j:ℝ) ≤ 3/2 * M * (3744 * q * (G*Λ^2)) := by rw [← xj]; exact mul_le_mul_of_nonneg_right m3 Z0.le
        have q3 : (j:ℝ) ≤ 3/2 * u * (288 * q * (G*Λ)) := by rw [← yj]; exact mul_le_mul_of_nonneg_right v3 W0.le
        have q3' := pow_le_pow_left₀ j0 q3 k
        have q4 := mul_le_mul q2 q3' (by positivity) (by positivity)
        have q0' : 0 ≤ 40 * Λ * h * H.E u := by positivity
        have q5 := mul_le_mul_of_nonneg_left q4 q0'
        have q6 : 0 ≤ 224640 * q * (432 * q)^k * (M * (G^(k+1) * Λ^(k+3) * h)) := by positivity
        have q7 := mul_le_mul_of_nonneg_left Fu q6
        calc _ = 40 * Λ * h * H.E u * (j * j^k) := by ring
          _ ≤ _ := q5
          _ = 224640 * q * (432 * q)^k * (M * (G^(k+1) * Λ^(k+3) * h)) * (u^k * H.E u) := by
              rw [show 3/2 * (u:ℝ) * (288 * q * (G*Λ)) = 432 * q * (G * (Λ * u)) by ring, mul_pow, mul_pow, mul_pow]; ring
          _ ≤ _ := q7
          _ = _ := by rw [hY, eC]; ring
      have t3 := mul_le_mul_of_nonneg_left t1' M0.le
      have s' := mul_le_mul_of_nonneg_right s (show 0 ≤ (j:ℝ)^k by positivity)
      have : (M:ℝ) * (j^(k+1) * H.E j) ≤ M * Y := by
        calc (M:ℝ) * ((j:ℝ)^(k+1) * H.E j) = (M:ℝ) * (j * H.E j) * j^k := by ring
          _ ≤ _ := s'
          _ = M * (j^k * (G * Λ * (24 * u + 312 * M * Λ) * H.E (j/2))) + 40 * Λ * h * H.E u * j * j^k := by ring
          _ ≤ M * (1/2 * Y) + M * (1/2 * Y) := add_le_add t3 t2
          _ = _ := by ring
      exact le_of_mul_le_mul_left this M0
/-- product of the constants of the first `k` rounds -/
def csts : ℕ → ℝ
  | 0 => 1
  | k+1 => cst k * csts k
lemma csts_pos : ∀ k, 1 ≤ csts k
  | 0 => le_rfl
  | k+1 => one_le_mul_of_one_le_of_one_le ((show (1:ℝ) ≤ 7488 * 3^k by have : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
                                                                       linarith).trans (cst_pos k)) (csts_pos k)
lemma tri1 (k : ℕ) : (k+1)*(k+2)/2 = k*(k+1)/2 + (k+1) := by
  rw [show (k+1)*(k+2) = k*(k+1) + (k+1)*2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
lemma tri2 (k : ℕ) : (k+1)*(k+1+5)/2 = k*(k+5)/2 + (k+3) := by
  rw [show (k+1)*(k+1+5) = k*(k+5) + (k+3)*2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
include hB in
theorem rounds (H : Run w n R) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (k : ℕ) :
    ∀ j < R, (j:ℝ)^k * H.E j ≤ csts k * (n * G^(k*(k+1)/2) * Λ^(k*(k+5)/2) * h^k) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast H.n1
  have L0 : 0 ≤ Λ := by rw [hΛ]; positivity
  induction k with
  | zero => intro j hj; simpa [csts] using E0_le H j hj.le
  | succ k ih =>
    have c := csts_pos k
    intro j hj
    refine (round hB H h1 hΛ k (by positivity) ih j hj).trans_eq ?_
    rw [tri1, tri2, pow_add (G:ℝ), pow_add Λ, csts, pow_succ (h:ℝ)]; ring
include hB in
/-- the number of steps, for every `k` -/
theorem steps_all (H : Run w n R) (h1 : 1 ≤ h) {Λ : ℝ} (hΛ : Λ = Nat.log 2 n.toNat + 6) (k : ℕ) :
    (R:ℝ)^(k+1) ≤ 2 * 3^k * csts k * (n * G^(k*(k+1)/2) * Λ^(k*(k+5)/2) * h^k) := by
  have L6 : 6 ≤ Λ := by have : (0:ℝ) ≤ Nat.log 2 n.toNat := by positivity
                        linarith
  have G1 : (1:ℝ) ≤ G := by exact_mod_cast B.G1
  have h1' : (1:ℝ) ≤ h := by exact_mod_cast h1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast H.n1
  have c1 := csts_pos k
  have q1 : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = csts k * (n * G^(k*(k+1)/2) * Λ^(k*(k+5)/2) * h^k) := ⟨_, rfl⟩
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
/-- the output has at most `2 R + 1` symbols for a run of `R` steps -/
theorem out_le [DecidableEq α] {s : List α} (s0 : s ≠ []) (g : Grammar α) (hg : g.exp g.start = s) {t : ℕ} {T : List (α ⊕ ℕ)} (hr : RePair s t T) (stop : ∀ u v, cnt u v T ≤ 1)
    {h : ℕ} (hh : ∀ v, g.rk v < h) : ∃ (R : ℕ) (H : Run (letterAt s) s.length R) (B : Hier (letterAt s) s.length g.size), Deep B h ∧ 2 * t + T.length ≤ 2 * R + 1 := by
  obtain ⟨h0, rfl⟩ := hr.hist
  obtain ⟨R, tR, h1, e1, e2⟩ := Hist.full _ t h0 le_rfl
  rw [← e1] at stop ⊢
  obtain ⟨H, hH⟩ := h1.run s0
  obtain ⟨B, hB⟩ := g.hier3 hg s0 hh
  refine ⟨R, H, B, hB, ?_⟩
  have E1 : ∀ i ≤ R, (h1.T i).length = H.E i + 1 := by
    intro i hi
    have := H.card_two hi
    unfold Run.E
    rw [hH] at this ⊢
    unfold Hist.C at this ⊢
    rw [cu_card (h1.pos i hi)] at this ⊢; omega
  have f1 : ∀ i ∈ Ico t R, H.f i ≤ 1 := by
    intro i hi
    obtain ⟨i1, i2⟩ := mem_Ico.1 hi
    refine (H.f_anti i1 i2).trans ?_
    have tR' : t < R := by omega
    have hz := h1.l_new tR'
    have m := cnt_mem _ (h1.p1 t tR')
    unfold Run.f; rw [hH, hH]; unfold Hist.C; rw [h1.st t tR', rep_removed hz (h1.pos t tR) (by rw [hz]; have := h1.pos t tR _ m.1; have := h1.pos t tR _ m.2; omega) 0]
    exact stop _ _
  have S := H.sum_f tR le_rfl
  have S2 : ∑ r ∈ Ico t R, H.f r ≤ R - t := by
    have := sum_le_card_nsmul _ _ 1 f1; rwa [Nat.card_Ico, smul_eq_mul, mul_one] at this
  have a1 := E1 t tR; have a2 := E1 R le_rfl
  omega
/-- **All `k`.** For every `k` there is a constant `C`, the same for all words and grammars, with `|output| ^ (k+1) ≤ C · n · |g| ^ (k(k+1)/2) · (6 + ⌊log₂ n⌋) ^ (k(k+5)/2) · h ^ k`.
For small grammars a larger `k` is better, for `k = 2` the exponent of `n` in the ratio is `1/3` for every size. -/
theorem re_pair_all (k : ℕ) : ∃ C : ℝ, ∀ (α : Type) [DecidableEq α] (s : List α) (_ : s ≠ []) (g : Grammar α) (_ : g.exp g.start = s) (t : ℕ) (T : List (α ⊕ ℕ)) (_ : RePair s t T) (_ : ∀ u v, cnt u v T ≤ 1)
    (h : ℕ) (_ : ∀ v, g.rk v < h), ((2 * t + T.length : ℕ) : ℝ)^(k+1) ≤ C * s.length * g.size^(k*(k+1)/2) * (Nat.log 2 s.length + 6 : ℝ)^(k*(k+5)/2) * h^k := by
  refine ⟨3^(k+1) * (2 * 3^k * csts k), fun α _ s s0 g hg t T hr stop h hh => ?_⟩
  obtain ⟨R, H, B, hB, tot⟩ := out_le s0 g hg hr stop hh
  have hp : 1 ≤ h := by have := hh g.start; omega
  have M := steps_all hB H hp rfl k
  rw [Int.toNat_natCast, Int.cast_natCast] at M
  have c1 := csts_pos k
  have n1 : (1:ℝ) ≤ s.length := by exact_mod_cast List.length_pos_iff.2 s0
  have g1 : (1:ℝ) ≤ g.size := by exact_mod_cast B.G1
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have l1 : (1:ℝ) ≤ Nat.log 2 s.length + 6 := by have : (0:ℝ) ≤ Nat.log 2 s.length := by positivity
                                                 linarith
  rcases Nat.eq_zero_or_pos R with hR | hR
  · have t1 : ((2 * t + T.length : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : 2 * t + T.length ≤ 1)
    refine (pow_le_one₀ (by positivity) t1).trans ?_
    have q1 : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
    have q2 : (1:ℝ) ≤ 3^(k+1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le q2 (one_le_mul_of_one_le_of_one_le (by linarith) c1)) n1) (one_le_pow₀ g1)) (one_le_pow₀ l1)) (one_le_pow₀ h1)
  · have t1 : ((2 * t + T.length : ℕ) : ℝ) ≤ 3 * R := by exact_mod_cast (by omega : 2 * t + T.length ≤ 3 * R)
    calc _ ≤ (3 * (R:ℝ))^(k+1) := pow_le_pow_left₀ (by positivity) t1 _
      _ = 3^(k+1) * R^(k+1) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left M (by positivity)
      _ = _ := by ring
end RP
