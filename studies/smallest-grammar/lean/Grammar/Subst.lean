import Mathlib

/-! # Section 6: the binary substitution -/

namespace Grammar.Low

/-- two shapes for the parameter `r` -/
structure Two (r : ℕ) where
  X : Bool → ℕ → ℕ
  lt : ∀ c i, X c i < 4 ^ i
  one : ∀ c, X c 1 = 1
  ne : X false 2 ≠ X true 2
  r1 : 1 ≤ r

def Mm (r : ℕ) : ℕ := 4 ^ (r + 2)

/-- the positions of the letter `b` in the string with shape `x` -/
def IsB (r : ℕ) (x : ℕ → ℕ) (o : ℕ) : Prop := o = 4 ∨ ∃ i, 1 ≤ i ∧ i ≤ r + 1 ∧ o = 4 ^ i + x i

open Classical in
/-- letter `o` of the string with shape `x`; `true` is `b` -/
noncomputable def sh (r : ℕ) (x : ℕ → ℕ) (o : ℕ) : Bool := decide (IsB r x o)

variable {r : ℕ} (D : Two r)

noncomputable def Two.w (c : Bool) (o : ℕ) : Bool := sh r (D.X c) o

/-- letter `z` of `τ^h (c)`, continued periodically -/
noncomputable def Two.E : ℕ → Bool → ℕ → Bool
  | 0, c, _ => c
  | h + 1, c, z => D.w (Two.E h c (z / Mm r)) (z % Mm r)

theorem Mm_pos : 0 < Mm r := by unfold Mm; positivity

variable {D}

theorem isB_low {x : ℕ → ℕ} (h1 : x 1 = 1) {o : ℕ} (h : IsB r x o) : 4 ≤ o := by
  rcases h with h | ⟨i, hi, -, rfl⟩
  · omega
  · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) hi
    omega

theorem isB_high {x : ℕ → ℕ} (hx : ∀ i, x i < 4 ^ i) {o : ℕ} (h : IsB r x o) : 2 * o < Mm r := by
  have e : Mm r = 4 * 4 ^ (r + 1) := by unfold Mm; ring
  rcases h with h | ⟨i, hi, hi', rfl⟩
  · have : 4 ^ 1 ≤ 4 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) hi'
    have := hx i
    omega

/-- the gap after a `b` is larger than its position -/
theorem isB_gap {x : ℕ → ℕ} (hx : ∀ i, x i < 4 ^ i) (h1 : x 1 = 1) {o o' : ℕ} (h : IsB r x o)
    (h' : IsB r x o') (hlt : o < o') : o = 4 ∨ 2 * o < o' := by
  rcases h with h | ⟨i, hi, -, rfl⟩
  · exact Or.inl h
  · right
    rcases h' with h' | ⟨i', hi', -, rfl⟩
    · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) hi
      omega
    · have hii : i < i' := by
        by_contra hcon
        rcases eq_or_lt_of_le (not_lt.1 hcon) with e | e
        · subst e; omega
        · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show i' + 1 ≤ i from e)
          have := hx i'
          rw [pow_succ] at *; omega
      have h9 := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show i + 1 ≤ i' from hii)
      have := hx i
      rw [pow_succ] at h9; omega

theorem w_iff {c : Bool} {o : ℕ} : D.w c o = true ↔ IsB r (D.X c) o := by simp [Two.w, sh]

theorem w_low {c : Bool} {o : ℕ} (h : D.w c o = true) : 4 ≤ o := isB_low (D.one c) (w_iff.1 h)
theorem w_high {c : Bool} {o : ℕ} (h : D.w c o = true) : 2 * o < Mm r := isB_high (D.lt c) (w_iff.1 h)
theorem w_gap {c : Bool} {o o' : ℕ} (h : D.w c o = true) (h' : D.w c o' = true) (hlt : o < o') :
    o = 4 ∨ 2 * o < o' := isB_gap (D.lt c) (D.one c) (w_iff.1 h) (w_iff.1 h') hlt
theorem w_four (c : Bool) : D.w c 4 = true := w_iff.2 (Or.inl rfl)
theorem w_five (c : Bool) : D.w c 5 = true :=
  w_iff.2 (Or.inr ⟨1, le_rfl, by omega, by rw [D.one]; norm_num⟩)

theorem Mm_big (D : Two r) : 64 ≤ Mm r := by
  have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show 3 ≤ r + 2 by have := D.r1; omega)
  unfold Mm; omega

theorem w_inj {c c' : Bool} (h : ∀ o, o < Mm r → D.w c o = D.w c' o) : c = c' := by
  have key : D.X c 2 = D.X c' 2 := by
    have h1 : D.w c (4 ^ 2 + D.X c 2) = true :=
      w_iff.2 (Or.inr ⟨2, by norm_num, by have := D.r1; omega, rfl⟩)
    have h2 := h (4 ^ 2 + D.X c 2) (by have := w_high h1; omega)
    rw [h1] at h2
    have hl := D.lt c 2
    have hl' := D.lt c' 2
    rcases w_iff.1 h2.symm with h3 | ⟨i, i1, i2, h3⟩
    · omega
    · have hl'' := D.lt c' i
      have : i = 2 := by
        rcases Nat.lt_or_ge i 2 with h4 | h4
        · obtain rfl : i = 1 := by omega
          have := D.one c'; omega
        · by_contra hne
          have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show 3 ≤ i by omega)
          omega
      subst this; omega
  cases c <;> cases c' <;> first | rfl | exact absurd key D.ne | exact absurd key.symm D.ne

theorem E_succ (h : ℕ) (c : Bool) (z : ℕ) :
    D.E (h + 1) c z = D.w (D.E h c (z / Mm r)) (z % Mm r) := rfl

theorem E_block (h : ℕ) (c : Bool) {j o : ℕ} (ho : o < Mm r) :
    D.E (h + 1) c (j * Mm r + o) = D.w (D.E h c j) o := by
  rw [E_succ, mul_comm, Nat.mul_add_div Mm_pos, Nat.div_eq_of_lt ho, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ho, add_zero]

theorem E_split (h : ℕ) (c : Bool) (i : ℕ) : ∀ {j z : ℕ}, z < Mm r ^ i →
    D.E (h + i) c (j * Mm r ^ i + z) = D.E i (D.E h c j) z := by
  induction i with
  | zero => intro j z hz; simp at hz; subst hz; simp [Two.E]
  | succ i ih =>
    intro j z hz
    rw [← add_assoc, E_succ, E_succ]
    have e : j * Mm r ^ (i + 1) + z = Mm r * (j * Mm r ^ i) + z := by ring
    rw [e, Nat.mul_add_div Mm_pos, Nat.mul_add_mod, ih]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hz)

theorem E_inj (i : ℕ) : ∀ {c c' : Bool}, (∀ o, o < Mm r ^ i → D.E i c o = D.E i c' o) → c = c' := by
  induction i with
  | zero => intro c c' h; exact h 0 (by simp)
  | succ i ih =>
    intro c c' h
    refine w_inj (D := D) fun j hj => ih fun o ho => ?_
    have h1 := h (j * Mm r ^ i + o) (by rw [pow_succ']; nlinarith)
    rw [add_comm i 1, E_split 1 c i ho, E_split 1 c' i ho] at h1
    have e : ∀ c, D.E 1 c j = D.w c j := fun c => by
      rw [E_succ, Nat.mod_eq_of_lt hj]; rfl
    rwa [e, e] at h1

/-- the pair `b b` occurs only at offset 4 -/
theorem E_bb {h : ℕ} {c : Bool} {t : ℕ} (hc : h = 0 → c = false) (h1 : D.E h c t = true)
    (h2 : D.E h c (t + 1) = true) : t % Mm r = 4 := by
  rcases h with _ | h
  · rw [hc rfl] at h1; exact absurd h1 (by simp [Two.E])
  have hM := Mm_big D
  have e := Nat.div_add_mod t (Mm r)
  have hl := Nat.mod_lt t (Mm_pos (r := r))
  set o := t % Mm r
  have e' : t = t / Mm r * Mm r + o := by rw [mul_comm]; exact e.symm
  rw [e', E_block h c hl] at h1
  have h3 := w_high h1
  rw [e', add_assoc, E_block h c (by omega)] at h2
  rcases w_gap h1 h2 (by omega) with h4 | h4
  · exact h4
  · have := w_low h1; omega

theorem E_no_bab {h : ℕ} {c : Bool} {t : ℕ} (hc : h = 0 → c = false) (h1 : D.E h c t = true) :
    D.E h c (t + 2) = false := by
  rcases h with _ | h
  · rw [hc rfl] at h1; exact absurd h1 (by simp [Two.E])
  have hM := Mm_big D
  have e := Nat.div_add_mod t (Mm r)
  have hl := Nat.mod_lt t (Mm_pos (r := r))
  set o := t % Mm r
  have e' : t = t / Mm r * Mm r + o := by rw [mul_comm]; exact e.symm
  rw [e', E_block h c hl] at h1
  have h3 := w_high h1
  by_contra h2
  rw [Bool.not_eq_false, e', add_assoc, E_block h c (by omega)] at h2
  have := w_low h1
  rcases w_gap h1 h2 (by omega) with h4 | h4
  · rw [h4] at h1 h2
    rcases w_gap (w_five (D := D) _) h2 (by omega) with h5 | h5 <;> omega
  · omega

theorem ceil_tile (z : ℕ) {P : ℕ} (h : 0 < P) : ∃ J, z ≤ J * P ∧ J * P < z + P := by
  refine ⟨(z + P - 1) / P, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := z + P - 1) h; omega
  · have := Nat.div_mul_le_self (z + P - 1) P; omega

/-- Lemma "align": equal windows of length at least `3p` start at the same offset modulo `p` -/
theorem align {H L z z' : ℕ} (i : ℕ) (hi : i ≤ H) (hL : 3 * Mm r ^ i ≤ L)
    (he : ∀ o, o < L → D.E H false (z + o) = D.E H false (z' + o)) : z % Mm r ^ i = z' % Mm r ^ i := by
  have main : ∀ i, i ≤ H → 3 * Mm r ^ i ≤ L → ∀ z z', z ≤ z' →
      (∀ o, o < L → D.E H false (z + o) = D.E H false (z' + o)) → z % Mm r ^ i = z' % Mm r ^ i := by
    intro i
    induction i with
    | zero => intro _ _ z z' _ _; simp [Nat.mod_one]
    | succ i ih =>
      intro hi hL z z' hzz he
      have hM := Mm_big D
      have hp : 0 < Mm r ^ i := pow_pos Mm_pos _
      have hpp : Mm r ^ (i + 1) = Mm r * Mm r ^ i := pow_succ' _ _
      have h1 := ih (by omega) (by rw [hpp] at hL; nlinarith) z z' hzz he
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hzz).1 h1
      have hz' : z' = z + Mm r ^ i * q := by omega
      -- the first full tile
      obtain ⟨J, J1, J2⟩ : ∃ J, z ≤ J * Mm r ^ (i + 1) ∧ J * Mm r ^ (i + 1) < z + Mm r ^ (i + 1) := by
        exact ceil_tile z (by rw [hpp]; exact Nat.mul_pos Mm_pos hp)
      have ty : ∀ a, a = 4 ∨ a = 5 → D.E (H - i) false (J * Mm r + a + q) = true := by
        intro a ha
        have h2 : D.E (H - i) false (J * Mm r + a) = true := by
          obtain ⟨h, hh⟩ : ∃ h, H - i = h + 1 := ⟨H - i - 1, by omega⟩
          rw [hh, E_block h false (by omega)]
          rcases ha with rfl | rfl
          · exact w_four _
          · exact w_five _
        rw [← h2]
        refine E_inj (D := D) i fun o ho => ?_
        rw [← E_split (H - i) false i ho, ← E_split (H - i) false i ho, Nat.sub_add_cancel (by omega)]
        have e1 : (J * Mm r + a) * Mm r ^ i + o = z + ((J * Mm r ^ (i + 1) - z) + a * Mm r ^ i + o) := by
          have : (J * Mm r + a) * Mm r ^ i = J * Mm r ^ (i + 1) + a * Mm r ^ i := by rw [hpp]; ring
          omega
        have e2 : (J * Mm r + a + q) * Mm r ^ i + o =
            z' + ((J * Mm r ^ (i + 1) - z) + a * Mm r ^ i + o) := by
          have : (J * Mm r + a + q) * Mm r ^ i =
            J * Mm r ^ (i + 1) + a * Mm r ^ i + Mm r ^ i * q := by rw [hpp]; ring
          omega
        rw [e1, e2]
        refine (he _ ?_).symm
        have : a * Mm r ^ i ≤ 5 * Mm r ^ i := Nat.mul_le_mul_right _ (by omega)
        have : 64 * Mm r ^ i ≤ Mm r ^ (i + 1) := by rw [hpp]; exact Nat.mul_le_mul_right _ hM
        omega
      have h4 := E_bb (D := D) (h := H - i) (c := false) (t := J * Mm r + 4 + q) (fun _ => rfl)
        (ty 4 (Or.inl rfl)) (by have := ty 5 (Or.inr rfl); rwa [show J * Mm r + 5 + q = J * Mm r + 4 + q + 1 by ring] at this)
      have h5 : q % Mm r = 0 := by
        rw [show J * Mm r + 4 + q = 4 + q + J * Mm r by ring, Nat.add_mul_mod_self_right] at h4
        have h6 := Nat.div_add_mod q (Mm r)
        have h7 := Nat.mod_lt q (Mm_pos (r := r))
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 4 < Mm r by omega)] at h4
        by_contra hne
        rcases Nat.lt_or_ge (4 + q % Mm r) (Mm r) with h8 | h8
        · rw [Nat.mod_eq_of_lt h8] at h4; omega
        · rw [Nat.mod_eq_sub_mod h8, Nat.mod_eq_of_lt (by omega)] at h4; omega
      obtain ⟨q', rfl⟩ := Nat.dvd_of_mod_eq_zero h5
      rw [hz', show z + Mm r ^ i * (Mm r * q') = z + Mm r ^ (i + 1) * q' by rw [hpp]; ring,
        Nat.add_mul_mod_self_left]
  rcases le_total z z' with h | h
  · exact main i hi hL z z' h he
  · exact (main i hi hL z' z h fun o ho => (he o ho).symm).symm

end Grammar.Low
