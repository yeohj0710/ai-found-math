import Mathlib

/-! The random windows and the counts behind Lemma 3 (section 5). -/

open Finset
set_option linter.all false
namespace OrderedCuts
/-! The random lists of windows (Section 5), as a finite count. -/
variable {d : ℕ}
/-- start of the chosen part after `t` steps; `ω` are the choices -/
def st (ω : Fin (2*d) → Fin 16) (t : ℕ) : ℕ := 1 + ∑ u : Fin (2*d), if u.1 < t then (ω u : ℕ) * 16^(2*d-1-u) else 0
def LL (d : ℕ) : ℕ := 16^(2*d)
def BB (d : ℕ) : ℕ := LL d ^ 4
def DD (d j : ℕ) : ℕ := BB d ^ (LL d + 1 - j)
/-- the marks at stage `i` -/
def mk (ω : Fin (2*d) → Fin 16) (m i t : ℕ) : ℕ := if t ≤ i then m - DD d (st ω t) else m
/-- the outputs of `F` on the windows at stage `i` -/
def Y (F : (Fin d → ℕ) → ℕ) (ω : Fin (2*d) → Fin 16) (m i z : ℕ) : ℕ := F fun j => mk ω m i (z + j + 1)
def W (F : (Fin d → ℕ) → ℕ) (T : ℕ → ℕ) (ω : Fin (2*d) → Fin 16) (m i j : ℕ) : ℕ :=
  if j = 0 then 0 else ((range (d+1)).filter fun z => Y F ω m i z ≤ m - T j).card
variable {ω : Fin (2*d) → Fin 16}
lemma st_zero : st ω 0 = 1 := by simp [st]
lemma st_mono : Monotone (st ω) := by
  intro a b h; unfold st
  refine Nat.add_le_add_left (sum_le_sum fun u _ => ?_) _
  by_cases h1 : u.1 < a
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]; exact Nat.zero_le _
lemma st_succ {t : ℕ} (ht : t < 2*d) : st ω (t+1) = st ω t + (ω ⟨t, ht⟩ : ℕ) * 16^(2*d-1-t) := by
  unfold st
  rw [add_assoc]; congr 1
  have : ∀ u : Fin (2*d), (if u.1 < t+1 then (ω u : ℕ) * 16^(2*d-1-u) else 0) = (if u.1 < t then (ω u : ℕ) * 16^(2*d-1-u) else 0) + if u = ⟨t, ht⟩ then (ω u : ℕ) * 16^(2*d-1-u) else 0 := by
    intro u
    by_cases h : u = ⟨t, ht⟩
    · subst h; simp
    · have : u.1 ≠ t := fun h' => h (Fin.ext h')
      rw [if_neg h, add_zero]
      by_cases h2 : u.1 < t
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]
  rw [sum_congr rfl fun u _ => this u, sum_add_distrib, sum_ite_eq' univ, if_pos (mem_univ _)]
lemma pow_split {t : ℕ} (ht : t < 2*d) : 16^(2*d-t) = 16 * 16^(2*d-1-t) := by
  rw [show 2*d-t = (2*d-1-t)+1 by omega, pow_succ]; ring
lemma st_child {t : ℕ} (ht : t < 2*d) : st ω (t+1) + 16^(2*d-1-t) ≤ st ω t + 16^(2*d-t) := by
  rw [st_succ ht, pow_split ht]
  have := (ω ⟨t, ht⟩).2
  have h2 : ((ω ⟨t, ht⟩ : ℕ) + 1) * 16^(2*d-1-t) ≤ 16 * 16^(2*d-1-t) := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul] at h2; omega
lemma st_nest {t : ℕ} : ∀ u, t ≤ u → u ≤ 2*d → st ω u + 16^(2*d-u) ≤ st ω t + 16^(2*d-t) := by
  intro u h
  induction u, h using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ u h ih =>
    intro hu
    have := st_child (ω := ω) (show u < 2*d by omega)
    rw [show 2*d-(u+1) = 2*d-1-u by omega]
    exact this.trans (ih (by omega))
lemma st_le {t : ℕ} (ht : t ≤ 2*d) : st ω t + 16^(2*d-t) ≤ LL d + 1 := by
  have := st_nest (ω := ω) (t := 0) t (Nat.zero_le _) ht
  rw [st_zero] at this; unfold LL; simpa [add_comm] using this
lemma st_pos (t : ℕ) : 1 ≤ st ω t := by unfold st; omega
lemma BB_pos : 0 < BB d := by unfold BB LL; positivity
lemma DD_pos (j : ℕ) : 0 < DD d j := pow_pos BB_pos _
lemma DD_anti {a b : ℕ} (h : a ≤ b) : DD d b ≤ DD d a := Nat.pow_le_pow_right BB_pos (by omega)
lemma DD_step {j : ℕ} (hj : j ≤ LL d) : DD d j = BB d * DD d (j+1) := by
  unfold DD; rw [show LL d + 1 - j = (LL d + 1 - (j+1)) + 1 by omega, pow_succ]; ring
lemma mk_mono {m i t t' : ℕ} (h : t ≤ t') : mk ω m i t ≤ mk ω m i t' := by
  unfold mk
  have := DD_anti (d := d) (st_mono (ω := ω) h)
  split_ifs <;> omega
lemma mk_succ {m i t : ℕ} : mk ω m (i+1) t ≤ mk ω m i t := by unfold mk; split_ifs <;> omega
lemma mk_shift {m i t : ℕ} : mk ω m i t ≤ mk ω m (i+1) (t+1) := by
  unfold mk
  have := DD_anti (d := d) (st_mono (ω := ω) (show t ≤ t+1 by omega))
  split_ifs <;> omega
variable {F : (Fin d → ℕ) → ℕ} {T : ℕ → ℕ} {m : ℕ}
lemma Y_mono (hF : Monotone F) (i : ℕ) : Monotone (Y F ω m i) := fun a b h => hF fun j => mk_mono (by omega)
lemma Y_succ (hF : Monotone F) (i z : ℕ) : Y F ω m (i+1) z ≤ Y F ω m i z := hF fun j => mk_succ
lemma Y_shift (hF : Monotone F) (i z : ℕ) : Y F ω m i z ≤ Y F ω m (i+1) (z+1) := hF fun j => by
  show mk ω m i (z+j+1) ≤ mk ω m (i+1) (z+1+j+1)
  rw [show z+1+j.1+1 = (z+j.1+1)+1 by omega]; exact mk_shift
lemma W_succ_ge (hF : Monotone F) (i j : ℕ) : W F T ω m i j ≤ W F T ω m (i+1) j := by
  unfold W; split_ifs
  · exact le_rfl
  · refine card_le_card fun z hz => ?_
    rw [mem_filter] at hz ⊢
    exact ⟨hz.1, (Y_succ hF i z).trans hz.2⟩
lemma W_ge (hF : Monotone F) {i i' : ℕ} (h : i ≤ i') (j : ℕ) : W F T ω m i j ≤ W F T ω m i' j := by
  induction i', h using Nat.le_induction with
  | base => exact le_rfl
  | succ u h ih => exact ih.trans (W_succ_ge hF u j)
lemma W_succ_le (hF : Monotone F) (i j : ℕ) : W F T ω m (i+1) j ≤ W F T ω m i j + 1 := by
  unfold W; split_ifs
  · omega
  · have : (range (d+1)).filter (fun z => Y F ω m (i+1) z ≤ m - T j) ⊆ insert 0 (((range (d+1)).filter fun z => Y F ω m i z ≤ m - T j).image Nat.succ) := by
      intro z hz
      rw [mem_filter, mem_range] at hz
      rcases Nat.eq_zero_or_pos z with h | h
      · rw [h]; exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_image.2 ⟨z-1, ?_, by omega⟩)
        rw [mem_filter, mem_range]
        have := Y_shift (ω := ω) (m := m) hF i (z-1)
        rw [show z-1+1 = z by omega] at this
        exact ⟨by omega, this.trans hz.2⟩
    exact (card_le_card this).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
/-- thresholds: `T j` between `DD j / 2` and `DD j` -/
def Thresh (d : ℕ) (T : ℕ → ℕ) : Prop := ∀ j, 1 ≤ j → j ≤ LL d → DD d j < 2 * T j ∧ T j ≤ DD d j
lemma T_anti (hd : 0 < d) (hT : Thresh d T) {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 1 ≤ LL d) : T (j+1) ≤ T j := by
  have a := (hT j h1 (by omega)).1
  have b := (hT (j+1) (by omega) h2).2
  rw [DD_step (by omega)] at a
  have : 2 ≤ BB d := by
    unfold BB LL
    calc 2 ≤ 16 := by norm_num
      _ ≤ 16^(2*d) := Nat.le_self_pow (by omega) _
      _ ≤ (16^(2*d))^4 := Nat.le_self_pow (by omega) _
  have : 2 * DD d (j+1) ≤ BB d * DD d (j+1) := Nat.mul_le_mul_right _ this
  omega
lemma W_mono (hd : 0 < d) (hT : Thresh d T) (i : ℕ) {j j' : ℕ} (h : j ≤ j') (h' : j' ≤ LL d) : W F T ω m i j ≤ W F T ω m i j' := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ u h ih =>
    refine (ih (by omega)).trans ?_
    unfold W
    by_cases hu : u = 0
    · rw [if_pos hu]; exact Nat.zero_le _
    · rw [if_neg hu, if_neg (by omega)]
      refine card_le_card fun z hz => ?_
      rw [mem_filter] at hz ⊢
      have := T_anti hd hT (j := u) (by omega) h'
      exact ⟨hz.1, hz.2.trans (by omega)⟩
end OrderedCuts
