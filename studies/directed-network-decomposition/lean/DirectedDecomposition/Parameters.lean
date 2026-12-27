import DirectedDecomposition.Constants

/-! The parameters satisfy the conditions (section 7). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {k ξ : ℕ} {H K C N : ℝ} {g T : ℕ}

namespace Con
variable (S : Con k ξ H K C N g)
include S

/-- all numerical conditions for the acting colour -/
theorem numK (hT : (2:ℝ)^(2 * w0 k * T) ≤ N) {x x' y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2) (hx' : x + 1 / k ≤ x') (hy0 : 0 ≤ y) (hy : y ≤ 1) :
    NumK k g (nT g T) (bT g T) (bT g (T+1)) (g/16) (hh k ξ T) (2^ξ) ((ll k ξ T + 1 : ℕ) / nT g T) (1 / 2^(ll k ξ T))
      (2 * nz K N g T (k-1) / nT g T) (fun j => x * nz K N g T j) (fun j => x' * nz K N g T j) (mz k ξ K N g T)
      (fun j => nz K N g T j / 2^(e1 k T)) (fun j => nz K N g T j / 2^(e2 k ξ T))
      (fun j => 2^ξ * mz k ξ K N g T j / nT g T) (fun j => 2^ξ * (nz K N g T j / 2^(e2 k ξ T)) / nT g T)
      (fun j => La K g T * nz K N g T j / (2 * k)) (fun j => La K g T * nz K N g T j * (1 / 2^(2 * w0 k * (T+1))) / (64 * k * 2^ξ))
      (fun i j => y / 2^ξ * (mz k ξ K N g T i * mz k ξ K N g T j)) := by
  have hg := S.gpos; have hC := S.Cpos; have hK := S.hK1; have hk := S.hk; have hH := S.hH1; have hN := S.hN
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0:ℝ) < k := by linarith
  have hX1 : (1:ℝ) ≤ 2^ξ := one_le_pow₀ (by norm_num)
  have h2T : (1:ℝ) ≤ 2^T := one_le_pow₀ (by norm_num)
  obtain ⟨n1, n2⟩ := S.nT_ge hT
  have hHT : 1 ≤ H * 2^T := by nlinarith
  have hn : (0:ℝ) < nT g T := by linarith
  have hnN : 0 < nT g T := by exact_mod_cast hn
  obtain ⟨s1, s2⟩ := S.hsmall (T := T)
  have hninv : 1 / (nT g T : ℝ) ≤ 8192 * 2^T / g := by
    have := one_div_le_one_div_of_le (by positivity) n1; rwa [one_div_div] at this
  have hP := S.P_le (T := T)
  have h8 := eight (T := T) (k := k) (by omega)
  have h4T : (1:ℝ) ≤ 4^T := one_le_pow₀ (by norm_num)
  have h8' : (8:ℝ)^(T*(k-1)) * 2^T ≤ 2^(3*k*T) := le_trans (le_mul_of_one_le_right (by positivity) h4T) h8
  have hKk : (1:ℝ) ≤ K^(k-1) := one_le_pow₀ hK
  have hw3 : 3 * k ≤ w0 k := by unfold w0; exact Nat.le_mul_of_pos_right _ (by positivity)
  -- P against g / 2 ^ T
  have hPg : 2 * 2^ξ * nz K N g T (k-1) ≤ 2^(3*k*T) * (g / (8192 * 2^T)) := by
    have hC2 := S.hC2
    calc _ ≤ 2 * 2^ξ * (K^(k-1) * 8^(T*(k-1)) * g / C) := by gcongr
      _ = (8192 * (2 * 2^ξ) * K^(k-1)) / C * ((8^(T*(k-1)) * 2^T) * (g / (8192 * 2^T))) := by field_simp
      _ ≤ 1 * (2^(3*k*T) * (g / (8192 * 2^T))) := by
          gcongr
          rw [div_le_one hC]; exact hC2
      _ = _ := one_mul _
  have hST := ST_nat g (T+1)
  have hSe : ST g (T+1) = ST g T + nT g T := rfl
  have hn8 : nT g T ≤ g / 4096 := Nat.div_le_div_left (Nat.le_mul_of_pos_right _ (by positivity)) (by norm_num)
  have hg4 : 4096 ≤ g := by omega
  refine numK_ok (a := (8 * (hh k ξ T : ℝ) + 10) * ((ll k ξ T + 1 : ℕ) / nT g T)) hk hk1 hX1 rfl S.Lpos hnN (by positivity) ?_ S.npos S.mpos nsucc (by positivity) ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by positivity) (by positivity) ?_ ?_ hx0 hx hx' hy0 hy
  · rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  · exact pow_le_pow_right₀ (by norm_num) (by unfold e2 hh; omega)
  · -- F1
    have hK' := S.hK
    calc _ = (8 * (hh k ξ T : ℝ) + 10) * ((ll k ξ T + 1 : ℕ) : ℝ) * (1 / nT g T) * (64 * k * 2^ξ) := by ring
      _ ≤ (H * 2^T) * (H * 2^T) * (8192 * 2^T / g) * (64 * k * 2^ξ) := by gcongr
      _ = (H^2 * 8192 * (64 * k * 2^ξ)) * 8^T / g := by
          rw [show (8:ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]; ring
      _ ≤ _ := by unfold La; gcongr
  · -- F3
    rw [div_le_iff₀ (by positivity)]
    have h1 : nz K N g T (k-1) ≤ 2 * 2^ξ * nz K N g T (k-1) := by
      have := S.npos (T := T) (k-1); nlinarith
    have h2 : (2:ℝ)^(3*k*T) ≤ 2^(e1 k T) := pow_le_pow_right₀ (by norm_num) (by unfold e1; nlinarith)
    calc _ ≤ 2^(3*k*T) * ((g:ℝ) / (8192 * 2^T)) := h1.trans hPg
      _ ≤ 2^(e1 k T) * (nT g T : ℝ) := mul_le_mul h2 n1 (by positivity) (by positivity)
      _ = (nT g T : ℝ) * 2^(e1 k T) := mul_comm _ _
  · -- F3'
    unfold mz
    rw [div_le_iff₀ (by positivity)]
    have h2 : (2:ℝ)^(3*k*T) ≤ 2^(ww k (k-1) * T) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by unfold ww; exact Nat.le_mul_of_pos_right _ (by positivity)))
    calc _ ≤ 2^(3*k*T) * ((g:ℝ) / (8192 * 2^T)) := hPg
      _ ≤ 2^(ww k (k-1) * T) * (nT g T : ℝ) := mul_le_mul h2 n1 (by positivity) (by positivity)
      _ = (nT g T : ℝ) * 2^(ww k (k-1) * T) := mul_comm _ _
  · -- F4
    have hC1 := S.hC
    have hlow : ((g:ℝ) / (8192 * 2^T))^2 ≤ (nT g T : ℝ)^2 := pow_le_pow_left₀ (by positivity) n1 2
    have he2 : (2:ℝ)^(e2 k ξ T) = 2^(hh k ξ T) * 2^(2 * w0 k * (T+1)) * 2^(3*k*T) := by unfold e2; rw [pow_add, pow_add]
    have h41 : (4 * (hh k ξ T : ℝ) + 1) ≤ H * 2^T := by have : (0:ℝ) ≤ hh k ξ T := Nat.cast_nonneg _; linarith
    have hnp := S.npos (T := T) (k-1)
    calc (4 * (hh k ξ T : ℝ) + 1) * 2 * nz K N g T (k-1) * 2^(hh k ξ T) * 2^ξ * (64 * k * 2^ξ)
        ≤ (H * 2^T) * 2 * (K^(k-1) * 8^(T*(k-1)) * g / C) * 2^(hh k ξ T) * 2^ξ * (64 * k * 2^ξ) := by gcongr
      _ = (H * 2 * 2^ξ * (64 * k * 2^ξ) * K^(k-1) * 2^26) / C * ((8^(T*(k-1)) * 2^T * 2^(hh k ξ T)) * (g / 2^26)) := by field_simp
      _ ≤ 1 * ((2^(3*k*T) * 2^(hh k ξ T)) * (g / 2^26)) := by
          gcongr
          rw [div_le_one hC]; exact hC1
      _ ≤ K * 2^T * ((2^(3*k*T) * 2^(hh k ξ T)) * (g / 2^26)) := by
          gcongr; nlinarith
      _ = La K g T * (1 / 2^(2 * w0 k * (T+1))) * 2^(e2 k ξ T) * ((g:ℝ) / (8192 * 2^T))^2 := by
          rw [he2]; unfold La; rw [show (8:ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]; field_simp; norm_num
      _ ≤ _ := by have := S.Lpos (T := T); gcongr
  · apply le_of_eq; unfold hh; rw [pow_add, pow_add]; ring
  · apply le_of_eq
    have : (2:ℝ)^(ll k ξ T) = 2 * 2^ξ * 2^(e2 k ξ T) := by unfold ll; rw [pow_add, pow_add]; ring
    rw [this]; field_simp
  · rw [mul_one_div, div_le_one (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by unfold ll e2; omega)
  · unfold bT; omega
  · unfold bT; omega
  · unfold bT; omega
  · omega
  · rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  · have hL : ll k ξ T + 1 ≤ nT g T := by have := s2.trans n2; exact_mod_cast this
    have h1 := pow_lam hnN hL
    have hp : (0:ℝ) < 2^(ll k ξ T) := by positivity
    have h3 : 1/2^(ll k ξ T) * (2:ℝ)^(ll k ξ T + 1) ≤ 1/2^(ll k ξ T) * (1 + ((ll k ξ T + 1 : ℕ):ℝ)/nT g T)^(nT g T) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 1/2^(ll k ξ T) * (2:ℝ)^(ll k ξ T + 1) = 2 := by rw [pow_succ]; field_simp
    have h5 : (1:ℝ)/2^(ll k ξ T) < 1 := by
      rw [div_lt_one hp]; exact one_lt_pow₀ (by norm_num) (by unfold ll; omega)
    linarith

/-- all numerical conditions for another colour, whose balls are at level `T'` -/
theorem numP (hT : (2:ℝ)^(2 * w0 k * T) ≤ N) {T' : ℕ} (h1T : T ≤ T') (h2T' : T' ≤ T + 1) {x x' y y' : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ 2) (hx' : x' ≤ 2) (hx0' : 0 ≤ x') (hy0 : 0 ≤ y) (hy : y ≤ 1) (hy' : y + 1 / (4 * k) ≤ y') :
    NumP k (2^ξ) ((8 * (hh k ξ T : ℝ) + 10) * ((ll k ξ T + 1 : ℕ) / nT g T)) (fun j => x * nz K N g T j) (fun j => x' * nz K N g T j)
      (fun j => 2^ξ * mz k ξ K N g T j / nT g T) (fun j => La K g T * nz K N g T j * (1 / 2^(2 * w0 k * (T+1))) / (64 * k * 2^ξ))
      (fun i j => y / 2^ξ * (mz k ξ K N g T' i * mz k ξ K N g T' j)) (fun i j => y' / 2^ξ * (mz k ξ K N g T' i * mz k ξ K N g T' j))
      (fun i j => mz k ξ K N g T' i * mz k ξ K N g T' j / (16 * k * 2^ξ)) := by
  have hg := S.gpos; have hK := S.hK1; have hk := S.hk; have hH := S.hH1
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0:ℝ) < k := by linarith
  have hX1 : (1:ℝ) ≤ 2^ξ := one_le_pow₀ (by norm_num)
  have h2T : (1:ℝ) ≤ 2^T := one_le_pow₀ (by norm_num)
  obtain ⟨n1, n2⟩ := S.nT_ge hT
  have hHT : 1 ≤ H * 2^T := by nlinarith
  have hn : (0:ℝ) < nT g T := by linarith
  obtain ⟨s1, s2⟩ := S.hsmall (T := T)
  have hninv : 1 / (nT g T : ℝ) ≤ 8192 * 2^T / g := by
    have := one_div_le_one_div_of_le (by positivity) n1; rwa [one_div_div] at this
  have hLa : La K g T ≤ La K g T' := by
    rcases Nat.eq_or_lt_of_le h1T with h | h
    · rw [h]
    · rw [show T' = T + 1 by omega]; exact S.La_le
  have hnz : ∀ j, nz K N g T j ≤ nz K N g T' j := by
    intro j
    rcases Nat.eq_or_lt_of_le h1T with h | h
    · rw [h]
    · rw [show T' = T + 1 by omega]; exact S.nz_le j
  have hLp := S.Lpos (T := T)
  have hLp' := S.Lpos (T := T')
  -- lower bound for products of thresholds
  have hprod : ∀ (i j e : ℕ), (ww k i + ww k j) * T' ≤ e → nz K N g T i * nz K N g T j / 2^e * (2 * 2^ξ) ≤ mz k ξ K N g T' i * mz k ξ K N g T' j := by
    intro i j e he
    have p1 := S.npos (T := T) i; have p2 := S.npos (T := T) j
    have p3 := S.npos (T := T') i; have p4 := S.npos (T := T') j
    have h3 : mz k ξ K N g T' i * mz k ξ K N g T' j = nz K N g T' i * nz K N g T' j / 2^((ww k i + ww k j) * T') * (2 * 2^ξ) * (2 * 2^ξ) := by
      unfold mz; rw [add_mul, pow_add]; field_simp
    rw [h3]
    have h4 : nz K N g T i * nz K N g T j / 2^e ≤ nz K N g T' i * nz K N g T' j / 2^((ww k i + ww k j) * T') := by
      have := hnz i; have := hnz j
      gcongr; norm_num
    have h5 : (1:ℝ) ≤ 2 * 2^ξ := by linarith
    have h6 : nz K N g T i * nz K N g T j / 2^e * (2 * 2^ξ) ≤ nz K N g T' i * nz K N g T' j / 2^((ww k i + ww k j) * T') * (2 * 2^ξ) := by gcongr
    exact h6.trans (le_mul_of_one_le_right (by positivity) h5)
  refine numP_ok (Λ := La K g T) (n := nT g T) (ρ := 1 / 2^(2 * w0 k * (T+1))) (W := 2^(w0 k)) hk1 hX1 (by positivity) hLp hn (by positivity) S.npos S.mpos S.mpos
    ?_ ?_ ?_ ?_ ?_ hx0 hx hx' hx0' hy0 hy hy'
  · intro j
    have p := S.npos (T := T') j
    unfold mz
    rw [nsucc]
    have h3 : (2:ℝ)^(ww k (j+1) * T') ≤ 2^(ww k j * T') := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (ww_succ k j))
    calc La K g T * (2 * 2^ξ * nz K N g T' j / 2^(ww k j * T')) = 2 * 2^ξ * (La K g T * nz K N g T' j) / 2^(ww k j * T') := by ring
      _ ≤ _ := by gcongr
  · intro i j hij hik
    have hw : (ww k (i+1) + ww k (j+1)) * T' ≤ ww k j * T + w0 k := by
      have h3 : ww k (i+1) ≤ ww k (j+1) := by
        unfold ww; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h4 := ww_two (k := k) (j := j) (by omega)
      have h5 := ww_le k j
      calc _ ≤ ww k j * T' := Nat.mul_le_mul_right _ (by omega)
        _ ≤ ww k j * (T+1) := Nat.mul_le_mul_left _ h2T'
        _ = ww k j * T + ww k j := by ring
        _ ≤ _ := by omega
    have h3 := hprod (i+1) (j+1) _ hw
    rw [nsucc, nsucc] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 2^(w0 k) by positivity)
    refine le_trans (le_of_eq ?_) h4
    unfold mz; rw [pow_add]; field_simp
  · intro i j
    have hw : (ww k (i+1) + ww k j) * T' ≤ 2 * w0 k * (T+1) := by
      have h3 := ww_le k (i+1); have h4 := ww_le k j
      exact Nat.mul_le_mul (by omega) h2T'
    have h3 := hprod (i+1) j _ hw
    rw [nsucc] at h3
    have p1 := S.npos (T := T) i; have p2 := S.npos (T := T) j
    refine le_trans ?_ h3
    have h5 : (1:ℝ) ≤ 2 * 2^ξ := by linarith
    have h6 : La K g T * nz K N g T i * nz K N g T j * (1 / 2^(2 * w0 k * (T+1))) = La K g T * nz K N g T i * nz K N g T j / 2^(2 * w0 k * (T+1)) := by ring
    rw [h6]; exact le_mul_of_one_le_right (by positivity) h5
  · have hK' := S.hK
    calc _ = (8 * (hh k ξ T : ℝ) + 10) * ((ll k ξ T + 1 : ℕ) : ℝ) * (1 / nT g T) * (64 * k * 2^ξ) := by ring
      _ ≤ (H * 2^T) * (H * 2^T) * (8192 * 2^T / g) * (64 * k * 2^ξ) := by gcongr
      _ = (H^2 * 8192 * (64 * k * 2^ξ)) * 8^T / g := by
          rw [show (8:ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]; ring
      _ ≤ _ := by unfold La; gcongr
  · have hK2 := S.hK2
    have h3 : (2:ℝ)^(w0 k) = 2^(3 * k * 2^k) := rfl
    have h28 : (2:ℝ)^T ≤ 8^T := pow_le_pow_left₀ (by norm_num) (by norm_num) T
    calc (2:ℝ)^(w0 k) * (2^ξ)^2 = (2^(3 * k * 2^k) * (2^ξ)^2 * 8192) / 8192 := by rw [h3]; field_simp
      _ ≤ K / 8192 := by gcongr
      _ = K * 2^T / g * (g / (8192 * 2^T)) := by field_simp
      _ ≤ La K g T * nT g T := by unfold La; gcongr
end Con

end Decomp
