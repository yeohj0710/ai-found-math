import CyclicFeedback.Windows

/-! The variation estimate for the windows. -/

open Finset
set_option linter.all false
namespace CyclicFeedback
variable {d : ℕ} {F : (Fin d → ℕ) → ℕ} {T : ℕ → ℕ} {m : ℕ}
/-- the old variation on the chosen part -/
def VV (F : (Fin d → ℕ) → ℕ) (T : ℕ → ℕ) (m : ℕ) (ω : Fin (2*d) → Fin 16) (t : ℕ) : ℕ :=
  W F T ω m t (st ω (t+1) + 16^(2*d-1-t) - 1) - W F T ω m t (st ω (t+1) - 1)
lemma sum_update {n : ℕ} (i : Fin n) (g : (Fin n → Fin 16) → ℕ) : ∑ ω, ∑ c, g (Function.update ω i c) = 16 * ∑ ω, g ω := by
  have h1 : ∑ ω, ∑ c, g (Function.update ω i c) = ∑ p : (Fin n → Fin 16) × Fin 16, g (Function.update p.1 i p.2) := by rw [Fintype.sum_prod_type]
  have h2 : ∑ p : (Fin n → Fin 16) × Fin 16, g (Function.update p.1 i p.2) = ∑ p : (Fin n → Fin 16) × Fin 16, g p.1 := by
    let e : (Fin n → Fin 16) × Fin 16 ≃ (Fin n → Fin 16) × Fin 16 :=
      { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
        invFun := fun p => (Function.update p.1 i p.2, p.1 i)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact Fintype.sum_equiv e _ _ fun p => rfl
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; rw [mul_sum]
lemma st_update {ω : Fin (2*d) → Fin 16} {t : ℕ} (ht : t < 2*d) (c : Fin 16) {u : ℕ} (hu : u ≤ t) : st (Function.update ω ⟨t, ht⟩ c) u = st ω u := by
  unfold st; congr 1
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v.1 < u
  · rw [if_pos h, if_pos h, Function.update_of_ne]
    intro h'; rw [h'] at h; simp at h; omega
  · rw [if_neg h, if_neg h]
lemma W_update {ω : Fin (2*d) → Fin 16} {t : ℕ} (ht : t < 2*d) (c : Fin 16) (j : ℕ) : W F T (Function.update ω ⟨t, ht⟩ c) m t j = W F T ω m t j := by
  have h : ∀ u, mk (Function.update ω ⟨t, ht⟩ c) m t u = mk ω m t u := by
    intro u; unfold mk
    by_cases hu : u ≤ t
    · rw [if_pos hu, if_pos hu, st_update ht c hu]
    · rw [if_neg hu, if_neg hu]
  unfold W Y; simp only [h]
/-- the variations on the 16 parts add up to the variation on the whole -/
lemma sum_children (hd : 0 < d) (hT : Thresh d T) {ω : Fin (2*d) → Fin 16} {t : ℕ} (ht : t < 2*d) :
    ∑ c, VV F T m (Function.update ω ⟨t, ht⟩ c) t = W F T ω m t (st ω t + 16^(2*d-t) - 1) - W F T ω m t (st ω t - 1) := by
  have hs := st_pos (ω := ω) t
  have hL := st_le (ω := ω) ht.le
  have hp := pow_split ht
  obtain ⟨q, hq⟩ : ∃ q, q = 16^(2*d-1-t) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have e : ∀ c : Fin 16, VV F T m (Function.update ω ⟨t, ht⟩ c) t = W F T ω m t (st ω t + (c.1+1) * q - 1) - W F T ω m t (st ω t + c.1 * q - 1) := by
    intro c
    unfold VV
    rw [W_update, W_update, st_succ ht, st_update ht c le_rfl, Function.update_self, ← hq]
    congr 2; ring_nf
  rw [sum_congr rfl fun c _ => e c, Fin.sum_univ_eq_sum_range (fun c => W F T ω m t (st ω t + (c+1) * q - 1) - W F T ω m t (st ω t + c * q - 1)) 16]
  have key : ∀ n, n ≤ 16 → ∑ c ∈ range n, (W F T ω m t (st ω t + (c+1) * q - 1) - W F T ω m t (st ω t + c * q - 1)) = W F T ω m t (st ω t + n * q - 1) - W F T ω m t (st ω t - 1) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ, ih (by omega)]
      have h1 : (n+1)*q ≤ 16 * q := Nat.mul_le_mul_right _ hn
      have h2 : (n+1)*q = n*q+q := by ring
      have a1 : W F T ω m t (st ω t - 1) ≤ W F T ω m t (st ω t + n * q - 1) := W_mono hd hT t (by omega) (by rw [hp, ← hq] at hL; omega)
      have a2 : W F T ω m t (st ω t + n * q - 1) ≤ W F T ω m t (st ω t + (n+1) * q - 1) := W_mono hd hT t (by omega) (by rw [hp, ← hq] at hL; omega)
      omega
  rw [key 16 le_rfl, hp, ← hq]
lemma W_zero (hd : 0 < d) (hT : Thresh d T) (hm : F (fun _ => m) = m) (hm1 : DD d 1 < m) (ω : Fin (2*d) → Fin 16) {j : ℕ} (hj : j ≤ LL d) : W F T ω m 0 j = 0 := by
  unfold W; split_ifs with h
  · rfl
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro z _
    have : Y F ω m 0 z = m := by
      unfold Y mk
      have : (fun j : Fin d => if z + j.1 + 1 ≤ 0 then m - DD d (st ω (z+j+1)) else m) = fun _ => m := by ext j; rw [if_neg (by omega)]
      rw [this, hm]
    rw [this]
    have := (hT j (by omega) hj).1
    have := DD_pos (d := d) j
    omega
/-- inequality (6), summed over all choices -/
theorem sum_VV (hd : 0 < d) (hF : Monotone F) (hT : Thresh d T) (hm : F (fun _ => m) = m) (hm1 : DD d 1 < m) :
    ∀ t, t < 2*d → 15 * ∑ ω, VV F T m ω t ≤ Fintype.card (Fin (2*d) → Fin 16)
  | 0, ht => by
    have : ∀ ω, VV F T m ω 0 = 0 := by
      intro ω; unfold VV
      rw [W_zero hd hT hm hm1, Nat.zero_sub]
      have h : st ω (0+1) + 16^(2*d-1-0) ≤ LL d + 1 := st_le (ω := ω) (t := 0+1) (by omega)
      omega
    simp [this]
  | t+1, ht => by
    have ih := sum_VV hd hF hT hm hm1 t (by omega)
    have h := sum_update ⟨t+1, ht⟩ (fun ω => VV F T m ω (t+1))
    simp only [sum_children hd hT ht] at h
    have : ∑ ω : Fin (2*d) → Fin 16, (W F T ω m (t+1) (st ω (t+1) + 16^(2*d-(t+1)) - 1) - W F T ω m (t+1) (st ω (t+1) - 1)) ≤ ∑ ω, (VV F T m ω t + 1) := by
      refine sum_le_sum fun ω _ => ?_
      unfold VV
      rw [show 2*d-(t+1) = 2*d-1-t by omega]
      have := W_succ_le (T := T) (ω := ω) (m := m) hF t (st ω (t+1) + 16^(2*d-1-t) - 1)
      have := W_succ_ge (T := T) (ω := ω) (m := m) hF t (st ω (t+1) - 1)
      omega
    rw [h, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at this
    omega
end CyclicFeedback
