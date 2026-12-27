import DirectedDecomposition.Conditions

/-! The parameters of the rounds (section 7). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

/-- the constants -/
structure Con (k ξ : ℕ) (H K C N : ℝ) (g : ℕ) : Prop where
  hk : 2 ≤ k
  hH1 : 1 ≤ H
  hK1 : 1 ≤ K
  hH : (8 * (ξ + 2 + 2 * (3 * k * 2^k)) + 10 + 16 * (3 * k * 2^k) + (2 * ξ + 4 + 4 * (3 * k * 2^k)) + (4 * (3 * k * 2^k) + 3 * k) : ℝ) ≤ H
  hK : H^2 * 8192 * (64 * k * 2^ξ) ≤ K
  hK2 : 2^(3 * k * 2^k) * (2^ξ)^2 * 8192 ≤ K
  hC : H * 2 * 2^ξ * (64 * k * 2^ξ) * K^(k-1) * 2^26 ≤ C
  hC2 : 8192 * (2 * 2^ξ) * K^(k-1) ≤ C
  hCH : (8192 * H * 4)^2 ≤ C
  hCg : C ≤ g
  hN : 1 ≤ N
  hNg : C * N ≤ (g:ℝ)^k

def w0 (k : ℕ) : ℕ := 3 * k * 2^k
def ww (k j : ℕ) : ℕ := 3 * k * 2^(k-j)
noncomputable def La (K : ℝ) (g T : ℕ) : ℝ := K * 8^T / g
noncomputable def nz (K N : ℝ) (g T j : ℕ) : ℝ := (La K g T)^j * N
noncomputable def mz (k ξ : ℕ) (K N : ℝ) (g T j : ℕ) : ℝ := 2 * 2^ξ * nz K N g T j / 2^(ww k j * T)
def nT (g T : ℕ) : ℕ := g / (4096 * 2^T)
def ST (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | T+1 => ST g T + nT g T
def bT (g T : ℕ) : ℕ := g / 16 - 12 * ST g T
def e1 (k T : ℕ) : ℕ := 2 * w0 k * (T+1) + 1
def hh (k ξ T : ℕ) : ℕ := ξ + 1 + e1 k T
def e2 (k ξ T : ℕ) : ℕ := hh k ξ T + 2 * w0 k * (T+1) + 3 * k * T
def ll (k ξ T : ℕ) : ℕ := ξ + 1 + e2 k ξ T

lemma ST_le (g T : ℕ) : 4096 * 2^T * ST g T + 2 * g ≤ 2 * g * 2^T := by
  induction T with
  | zero => simp [ST]
  | succ T ih =>
    have h1 : 4096 * 2^T * nT g T ≤ g := Nat.mul_div_le _ _
    simp only [ST, pow_succ]
    nlinarith

lemma ST_nat (g T : ℕ) : 12 * ST g T ≤ g / 128 := by
  have h := ST_le g T
  have h2 : 2^T * (4096 * ST g T) ≤ 2^T * (2 * g) := by nlinarith
  have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
  omega

variable {k ξ : ℕ} {H K C N : ℝ} {g T : ℕ}

lemma ww_le (k j : ℕ) : ww k j ≤ w0 k := by
  unfold ww w0; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
lemma ww_succ (k j : ℕ) : ww k (j+1) ≤ ww k j := by
  unfold ww; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
lemma ww_two {k j : ℕ} (h : j + 1 ≤ k) : 2 * ww k (j+1) = ww k j := by
  unfold ww; rw [show k - j = (k - (j+1)) + 1 by omega, pow_succ]; ring

lemma T_le_two (T : ℕ) : ((T:ℝ) + 1) ≤ 2^T := by exact_mod_cast (Nat.lt_two_pow_self : T < 2^T)

namespace Con
variable (S : Con k ξ H K C N g)
include S

lemma Cpos : 0 < C := by
  have h1 := S.hH1; have := S.hCH
  have : 0 < (8192 * H * 4)^2 := by positivity
  linarith
lemma gpos : (0:ℝ) < g := lt_of_lt_of_le S.Cpos S.hCg
lemma Lpos : 0 < La K g T := by have := S.gpos; have := S.hK1; unfold La; positivity
lemma npos (j : ℕ) : 0 < nz K N g T j := by have := S.Lpos (T := T); have := S.hN; unfold nz; positivity
lemma mpos (j : ℕ) : 0 < mz k ξ K N g T j := by have := S.npos (T := T) j; unfold mz; positivity
omit S in
lemma nsucc (j : ℕ) : nz K N g T (j+1) = La K g T * nz K N g T j := by unfold nz; rw [pow_succ]; ring

lemma La_le : La K g T ≤ La K g (T+1) := by
  have := S.gpos; have := S.hK1; unfold La
  have : (8:ℝ)^T ≤ 8^(T+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  gcongr

lemma nz_le (j : ℕ) : nz K N g T j ≤ nz K N g (T+1) j := by
  have := S.La_le (T := T); have := S.Lpos (T := T); have := S.hN; unfold nz; gcongr

lemma nz_two (j : ℕ) : 2 * nz K N g T (j+1) ≤ nz K N g (T+1) (j+1) := by
  have h1 := S.nz_le (T := T) j
  have h2 := S.Lpos (T := T); have h3 := S.npos (T := T) j
  rw [nsucc, nsucc]
  have h4 : La K g (T+1) = 8 * La K g T := by unfold La; rw [pow_succ]; ring
  rw [h4]
  have : La K g T * nz K N g T j ≤ La K g T * nz K N g (T+1) j := by gcongr
  have : 0 < La K g T * nz K N g T j := by positivity
  linarith

/-- growth of the range: `4 ^ T` is small against `g` -/
lemma range (hT : (2:ℝ)^(2 * w0 k * T) ≤ N) : 8192 * H * 4 * 4^T ≤ g := by
  have hg := S.gpos; have hC := S.Cpos; have hH := S.hH1; have hk := S.hk
  have h1 : (16:ℝ)^T ≤ g := by
    have h2 : N ≤ (g:ℝ)^k := by
      have h3 : (1:ℝ) ≤ C := by have := S.hCH; nlinarith
      have h4 : N ≤ C * N := le_mul_of_one_le_left (by linarith [S.hN]) h3
      exact h4.trans S.hNg
    have h5 : ((16:ℝ)^T)^k ≤ (g:ℝ)^k := by
      refine le_trans ?_ (hT.trans h2)
      rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h6 : 4 ≤ 2^k := by calc 4 = 2^2 := by norm_num
                                _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
      unfold w0
      calc 4 * (T * k) = k * T * 4 := by ring
        _ ≤ k * T * (2 * 3 * 2^k) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (3 * k * 2^k) * T := by ring
    exact le_of_pow_le_pow_left₀ (by omega) hg.le h5
  have h7 : (8192 * H * 4 * 4^T)^2 ≤ (g:ℝ)^2 := by
    have e : (8192 * H * 4 * 4^T)^2 = (8192 * H * 4)^2 * 16^T := by
      rw [mul_pow, ← pow_mul, mul_comm T 2, pow_mul]; norm_num
    rw [e, sq (g:ℝ)]
    exact mul_le_mul (S.hCH.trans S.hCg) h1 (by positivity) hg.le
  exact le_of_pow_le_pow_left₀ (by norm_num) hg.le h7

lemma nT_ge (hT : (2:ℝ)^(2 * w0 k * T) ≤ N) : (g:ℝ) / (8192 * 2^T) ≤ nT g T ∧ H * 2^T ≤ nT g T := by
  have hr := S.range hT
  have hH := S.hH1
  have h2 : (1:ℝ) ≤ 2^T := one_le_pow₀ (by norm_num)
  have h4 : (4:ℝ)^T = 2^T * 2^T := by rw [← mul_pow]; norm_num
  have hb : 4 * (H * 2^T) ≤ (g:ℝ) / (8192 * 2^T) := by
    rw [le_div_iff₀ (by positivity)]; rw [h4] at hr; linarith
  have h1 : (g:ℝ) / (4096 * 2^T) - 1 ≤ nT g T := by
    have := Nat.lt_floor_add_one ((g:ℝ) / ((4096 * 2^T : ℕ) : ℝ))
    rw [Nat.floor_div_eq_div] at this
    have h3 : ((g / (4096 * 2^T) : ℕ) : ℝ) = nT g T := rfl
    rw [h3] at this; push_cast at this; linarith
  have h5 : (g:ℝ) / (4096 * 2^T) = 2 * (g / (8192 * 2^T)) := by field_simp; ring
  have h6 : 1 ≤ H * 2^T := by nlinarith
  rw [h5] at h1
  constructor <;> linarith

omit S in
lemma nT_le (g T : ℕ) : (nT g T : ℝ) ≤ g / 4096 := by
  have h1 : nT g T ≤ g / 4096 := Nat.div_le_div_left (Nat.le_mul_of_pos_right _ (by positivity)) (by norm_num)
  have h2 := @Nat.cast_div_le ℝ _ _ _ g 4096
  have h3 : (nT g T : ℝ) ≤ ((g / 4096 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2; linarith

/-- the protected set is small -/
lemma P_le : nz K N g T (k-1) ≤ K^(k-1) * 8^(T*(k-1)) * g / C := by
  have hg := S.gpos; have hC := S.Cpos; have hK := S.hK1; have hk := S.hk
  unfold nz La
  have h1 : N ≤ (g:ℝ)^k / C := by rw [le_div_iff₀ hC]; linarith [S.hNg]
  calc _ ≤ (K * 8^T / g)^(k-1) * ((g:ℝ)^k / C) := by gcongr
    _ = K^(k-1) * 8^(T*(k-1)) * ((g:ℝ)^k / g^(k-1)) / C := by rw [div_pow, mul_pow, ← pow_mul]; ring
    _ = _ := by
        have : (g:ℝ)^k = g^(k-1) * g := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [this, mul_div_cancel_left₀ _ (by positivity)]

omit S in
lemma eight (hk : 1 ≤ k) : (8:ℝ)^(T*(k-1)) * 2^T * 4^T ≤ 2^(3*k*T) := by
  rw [show (8:ℝ) = 2^3 by norm_num, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]; nlinarith

lemma hsmall : (8 * (hh k ξ T : ℝ) + 10) ≤ H * 2^T ∧ ((ll k ξ T + 1 : ℕ) : ℝ) ≤ H * 2^T := by
  have h1 := T_le_two T
  have h0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have hH := S.hH
  set w : ℝ := 3 * k * 2^k with hw
  have hw0 : 0 ≤ w := by positivity
  have hwc : ((w0 k : ℕ) : ℝ) = w := by unfold w0; push_cast; rfl
  have hξ : (0:ℝ) ≤ ξ := Nat.cast_nonneg _
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hH2 : H * (T + 1) ≤ H * 2^T := mul_le_mul_of_nonneg_left h1 (by linarith [S.hH1])
  have key := mul_le_mul_of_nonneg_right hH (show (0:ℝ) ≤ T + 1 by linarith)
  have z1 := mul_nonneg hξ h0; have z2 := mul_nonneg hw0 h0; have z3 := mul_nonneg hk0 h0
  constructor
  · refine le_trans ?_ hH2
    unfold hh e1; push_cast; rw [hwc]; nlinarith
  · refine le_trans ?_ hH2
    unfold ll e2 hh e1; push_cast; rw [hwc]; nlinarith
end Con

end Decomp
