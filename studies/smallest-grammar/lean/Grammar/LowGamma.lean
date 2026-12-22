import Grammar.LowDelta

/-! # The attractor of the tight strings has `O(d r)` positions -/

open Classical Finset

namespace Grammar.Low

variable {r : ℕ} (D : Two r)

/-! ## Contexts -/

theorem w_false_small {D : Two r} (c : Bool) {o : ℕ} (h : o < 4 ∨ (5 < o ∧ o ≤ 10)) : D.w c o = false := by
  by_contra hc
  have hc : D.w c o = true := by
    rcases h8 : D.w c o with _ | _
    · rw [h8] at hc; exact absurd rfl hc
    · rfl
  rcases h with h | ⟨h, h'⟩
  · have := w_low hc; omega
  · rcases w_gap (w_five (D := D) c) hc h with h1 | h1 <;> omega

theorem ctx_pos (c₁ c₂ c₃ t : Bool) (hc : ¬ (c₁ = true ∧ c₃ = true)) : ∃ o, 1 ≤ o ∧ o + 1 < Mm r ∧
    D.w t (o - 1) = c₁ ∧ D.w t o = c₂ ∧ D.w t (o + 1) = c₃ := by
  have hM := Mm_big D
  rcases c₁ with _ | _ <;> rcases c₂ with _ | _ <;> rcases c₃ with _ | _
  · exact ⟨1, by omega, by omega, w_false_small t (by omega), w_false_small t (by omega), w_false_small t (by omega)⟩
  · exact ⟨3, by omega, by omega, w_false_small t (by omega), w_false_small t (by omega), w_four t⟩
  · have h1 : D.w t (4 ^ 2 + D.X t 2) = true :=
      w_iff.2 (Or.inr ⟨2, by norm_num, by have := D.r1; omega, rfl⟩)
    have h2 := w_high h1
    refine ⟨4 ^ 2 + D.X t 2, by omega, by omega, ?_, h1, ?_⟩
    · by_contra hc
      have hc := Bool.not_eq_false _ ▸ hc
      rcases w_gap hc h1 (by omega) with h | h <;> omega
    · by_contra hc
      have hc := Bool.not_eq_false _ ▸ hc
      rcases w_gap h1 hc (by omega) with h | h <;> omega
  · exact ⟨4, by omega, by omega, w_false_small t (by omega), w_four t, w_five t⟩
  · exact ⟨6, by omega, by omega, w_five t, w_false_small t (by omega), w_false_small t (by omega)⟩
  · exact absurd ⟨rfl, rfl⟩ hc
  · exact ⟨5, by omega, by omega, w_four t, w_five t, w_false_small t (by omega)⟩
  · exact absurd ⟨rfl, rfl⟩ hc

noncomputable def pos (c : Bool × Bool × Bool) (t : Bool) : ℕ :=
  if h : ¬ (c.1 = true ∧ c.2.2 = true) then (ctx_pos D c.1 c.2.1 c.2.2 t h).choose else 0

/-! ## Paths -/

/-- the path of a demand: index of its tile at depth `h` -/
noncomputable def Jp (c : Bool × Bool × Bool) (s ε : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => Jp c s ε h * Mm r + if (h + ε) % 2 = 0 then s else pos D c (D.E h false (Jp c s ε h))

variable {D}

theorem pos_spec {c : Bool × Bool × Bool} (hc : ¬ (c.1 = true ∧ c.2.2 = true)) (t : Bool) :
    1 ≤ pos D c t ∧ pos D c t + 1 < Mm r ∧ D.w t (pos D c t - 1) = c.1 ∧ D.w t (pos D c t) = c.2.1 ∧
      D.w t (pos D c t + 1) = c.2.2 := by
  unfold pos; rw [dif_pos hc]; exact (ctx_pos D c.1 c.2.1 c.2.2 t hc).choose_spec

theorem Jp_lt {c : Bool × Bool × Bool} (hc : ¬ (c.1 = true ∧ c.2.2 = true)) {s ε : ℕ} (hs : s < Mm r)
    (h : ℕ) : Jp D c s ε h < Mm r ^ h := by
  induction h with
  | zero => simp [Jp]
  | succ h ih =>
    have h1 := (pos_spec (D := D) hc (D.E h false (Jp D c s ε h))).2.1
    have h2 : (Jp D c s ε h + 1) * Mm r ≤ Mm r ^ h * Mm r := Nat.mul_le_mul_right _ ih
    rw [pow_succ]
    simp only [Jp]
    rw [Nat.succ_mul] at h2
    split_ifs <;> omega

theorem Jp_end {c : Bool × Bool × Bool} (hc : ¬ (c.1 = true ∧ c.2.2 = true)) {s ε : ℕ} (hs : s < Mm r)
    (h d : ℕ) : Jp D c s ε h * Mm r ^ d ≤ Jp D c s ε (h + d) ∧
      Jp D c s ε (h + d) < (Jp D c s ε h + 1) * Mm r ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := (pos_spec (D := D) hc (D.E (h + d) false (Jp D c s ε (h + d)))).2.1
    have h2 := Nat.mul_le_mul_right (Mm r) ih.1
    have h3 := Nat.mul_le_mul_right (Mm r) (Nat.succ_le_of_lt ih.2)
    rw [mul_assoc, ← pow_succ] at h2 h3
    rw [Nat.succ_mul] at h3
    rw [← add_assoc]
    simp only [Jp]
    split_ifs <;> constructor <;> omega

/-- before a selection step the path is at a tile with the right context -/
theorem Jp_ctx {c : Bool × Bool × Bool} (hc : ¬ (c.1 = true ∧ c.2.2 = true)) {s ε h : ℕ}
    (hs : s < Mm r) (he : (h + 1 + ε) % 2 = 0) :
    1 ≤ Jp D c s ε (h + 1) ∧ Jp D c s ε (h + 1) + 1 < Mm r ^ (h + 1) ∧
      D.E (h + 1) false (Jp D c s ε (h + 1) - 1) = c.1 ∧ D.E (h + 1) false (Jp D c s ε (h + 1)) = c.2.1 ∧
      D.E (h + 1) false (Jp D c s ε (h + 1) + 1) = c.2.2 := by
  have hj := Jp_lt (D := D) hc (ε := ε) hs h
  set j := Jp D c s ε h with hjd
  obtain ⟨p1, p2, p3, p4, p5⟩ := pos_spec (D := D) hc (D.E h false j)
  have e : Jp D c s ε (h + 1) = j * Mm r + pos D c (D.E h false j) := by
    simp only [Jp]; rw [if_neg (by omega)]
  set o := pos D c (D.E h false j)
  have h2 : (j + 1) * Mm r ≤ Mm r ^ h * Mm r := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h2
  rw [e, pow_succ, show j * Mm r + o - 1 = j * Mm r + (o - 1) by omega, add_assoc (j * Mm r) o 1,
    E_block h false (by omega), E_block h false (by omega), E_block h false (by omega)]
  exact ⟨by omega, by omega, p3, p4, p5⟩

/-! ## Selected children -/

variable (D)

noncomputable def bs (c : Bool) (i : ℕ) : ℕ := if i = 0 then 4 else 4 ^ i + D.X c i

noncomputable def Sel : Finset ℕ := {0, 1, Mm r - 1} ∪
  (((univ : Finset Bool) ×ˢ range (r + 2)) ×ˢ range 4).image fun x => bs D x.1.1 x.1.2 + x.2 - 1

variable {D}

theorem Sel_card : (Sel D).card ≤ 27 * r := by
  have := D.r1
  refine (card_union_le _ _).trans ((Nat.add_le_add card_le_three card_image_le).trans ?_)
  simp; omega

theorem mem_Sel {c : Bool} {b k : ℕ} (hb : D.w c b = true) (hk : k < 4) : b + k - 1 ∈ Sel D := by
  refine mem_union_right _ (mem_image.2 ?_)
  rcases w_iff.1 hb with rfl | ⟨i, i1, i2, rfl⟩
  · exact ⟨((c, 0), k), by simp [hk], by simp [bs]⟩
  · refine ⟨((c, i), k), by simp [hk]; omega, ?_⟩
    simp only [bs]; rw [if_neg (by omega)]

theorem run_start (f : ℕ → Bool) (c : ℕ) : ∃ ρ, ρ ≤ c ∧ (∀ i, ρ ≤ i → i < c → f i = false) ∧
    (ρ = 0 ∨ ∃ g, ρ = g + 1 ∧ f g = true) := by
  induction c with
  | zero => exact ⟨0, le_rfl, fun i _ h => absurd h (by omega), Or.inl rfl⟩
  | succ c ih =>
    rcases h : f c with _ | _
    · obtain ⟨ρ, h1, h2, h3⟩ := ih
      refine ⟨ρ, by omega, fun i i1 i2 => ?_, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 i2 with i2 | rfl
      exacts [h2 i i1 i2, h]
    · exact ⟨c + 1, le_rfl, fun i i1 i2 => absurd i2 (by omega), Or.inr ⟨c, rfl, h⟩⟩

/-- every window can be moved so that it contains a selected child -/
theorem select {H h z L : ℕ} (hh : h < H) (h1 : 2 * Mm r ^ (H - h - 1) ≤ L)
    (h2 : L < 2 * Mm r ^ (H - h)) (hN : z + L ≤ Mm r ^ H) :
    ∃ J s z₁, s ∈ Sel D ∧ s < Mm r ∧ z₁ + L ≤ Mm r ^ H ∧
      (∀ o, o < L → D.E H false (z + o) = D.E H false (z₁ + o)) ∧
      z₁ ≤ (J * Mm r + s) * Mm r ^ (H - h - 1) ∧ (J * Mm r + s + 1) * Mm r ^ (H - h - 1) ≤ z₁ + L ∧
      J * Mm r ^ (H - h) ≤ z₁ + Mm r ^ (H - h) ∧ z₁ + L ≤ (J + 2) * Mm r ^ (H - h) := by
  have hM := Mm_big D
  have hp : 0 < Mm r ^ (H - h - 1) := pow_pos Mm_pos _
  have hP : Mm r ^ (H - h) = Mm r * Mm r ^ (H - h - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hsplit : ∀ {j z}, z < Mm r ^ (H - h - 1) →
      D.E H false (j * Mm r ^ (H - h - 1) + z) = D.E (H - h - 1) (D.E (h + 1) false j) z := by
    intro j z hz
    have := E_split (D := D) (h + 1) false (H - h - 1) (j := j) hz
    rwa [show h + 1 + (H - h - 1) = H by omega] at this
  set p := Mm r ^ (H - h - 1)
  set P := Mm r ^ (H - h)
  have hPp : 0 < P := by rw [hP]; exact Nat.mul_pos (by omega) hp
  have hMp : p ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨a, z0, hz0, rfl⟩ : ∃ a z0, z0 < P ∧ z = a * P + z0 :=
    ⟨z / P, z % P, Nat.mod_lt _ hPp, by rw [mul_comm]; exact (Nat.div_add_mod z P).symm⟩
  have m1 : (a + 1) * P = a * P + P := by ring
  have m2 : (a + 2) * P = a * P + 2 * P := by ring
  have m3 : (a + 1 + 2) * P = a * P + 3 * P := by ring
  have m4 : (a * Mm r) * p = a * P := by rw [hP]; ring
  have m5 : ((a + 1) * Mm r) * p = a * P + P := by rw [hP]; ring
  have m6 : (a * Mm r + (Mm r - 1) + 1) * p = a * P + P := by
    rw [add_assoc, Nat.sub_add_cancel (by omega), hP]; ring
  have m7 : (a * Mm r + (Mm r - 1)) * p + p = a * P + P := by rw [← m6]; ring
  by_cases hA : z0 + L ≤ P
  swap
  · by_cases hB : 2 * P < z0 + L ∨ P < z0 + p
    · refine ⟨a + 1, 0, a * P + z0, by simp [Sel], by omega, hN, fun _ _ => rfl, ?_, ?_, by omega, by omega⟩
      · rw [add_zero, m5]; omega
      · rw [add_zero, Nat.succ_mul, m5]; omega
    · exact ⟨a, Mm r - 1, a * P + z0, by simp [Sel], by omega, hN, fun _ _ => rfl, by omega,
        by rw [m6]; omega, by omega, by omega⟩
  -- one parent
  set t := D.E h false a with ht
  have ety : ∀ c, c < Mm r → D.E (h + 1) false (a * Mm r + c) = D.w t c := fun c hc => E_block h false hc
  obtain ⟨c0, f, hf, rfl⟩ : ∃ c0 f, f < p ∧ z0 = c0 * p + f :=
    ⟨z0 / p, z0 % p, Nat.mod_lt _ hp, by rw [mul_comm]; exact (Nat.div_add_mod z0 p).symm⟩
  have hin : ∀ c, c * p < P → c < Mm r := fun c hc => by
    rw [hP] at hc; exact Nat.lt_of_mul_lt_mul_right hc
  have c0M : c0 + 1 < Mm r := hin _ (by rw [Nat.succ_mul]; omega)
  have here : ∀ s, c0 + 1 ≤ s → s * p + p ≤ c0 * p + f + L → s ∈ Sel D → s < Mm r → _ :=
    fun s s1 s2 s3 s4 => (⟨a, s, a * P + (c0 * p + f), s3, s4, hN, fun _ _ => rfl, by
      have := Nat.mul_le_mul_right p s1
      rw [Nat.succ_mul] at this
      rw [add_mul, m4]; omega, by rw [Nat.succ_mul, add_mul, m4]; omega, by omega, by omega⟩ :
      ∃ J s z₁, s ∈ Sel D ∧ s < Mm r ∧ z₁ + L ≤ Mm r ^ H ∧
        (∀ o, o < L → D.E H false (a * P + (c0 * p + f) + o) = D.E H false (z₁ + o)) ∧
        z₁ ≤ (J * Mm r + s) * p ∧ (J * Mm r + s + 1) * p ≤ z₁ + L ∧
        J * P ≤ z₁ + P ∧ z₁ + L ≤ (J + 2) * P)
  have q1 : (c0 + 1) * p = c0 * p + p := by ring
  by_cases k1 : D.w t (c0 + 1) = true
  · exact here (c0 + 1) le_rfl (by omega) (by simpa using mem_Sel k1 (k := 1) (by omega)) c0M
  by_cases k2 : D.w t c0 = true
  · exact here (c0 + 1) le_rfl (by omega) (by simpa using mem_Sel k2 (k := 2) (by omega)) c0M
  by_cases k3 : ∃ c', c0 + 2 ≤ c' ∧ c' * p < c0 * p + f + L ∧ D.w t c' = true
  · obtain ⟨c', e1, e2, e3⟩ := k3
    have e4 := hin c' (by omega)
    refine here (c' - 1) (by omega) ?_ (by simpa using mem_Sel e3 (k := 0) (by omega)) (by omega)
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]; omega
  have allA : ∀ c, c0 ≤ c → c * p < c0 * p + f + L → D.w t c = false := by
    intro c e1 e2
    rcases h8 : D.w t c with _ | _
    · rfl
    · exfalso
      rcases Nat.lt_or_ge c (c0 + 2) with e3 | e3
      · rcases (by omega : c = c0 ∨ c = c0 + 1) with rfl | rfl
        exacts [k2 h8, k1 h8]
      · exact k3 ⟨c, e3, e2, h8⟩
  obtain ⟨ρ, ρ1, ρ2, ρ3⟩ := run_start (D.w t) c0
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ρ1
  have q2 : (ρ + u) * p = ρ * p + u * p := by ring
  have q3 : (a * Mm r + (ρ + 1)) * p = a * P + ρ * p + p := by rw [add_mul, m4]; ring
  refine ⟨a, ρ + 1, a * P + (ρ * p + f), ?_, by omega, by omega, fun o ho => ?_, by omega,
    by rw [Nat.succ_mul, q3]; omega, by omega, by omega⟩
  · rcases ρ3 with rfl | ⟨g, rfl, hg⟩
    · simp [Sel]
    · simpa using mem_Sel hg (k := 3) (by omega)
  · obtain ⟨v, f', hf', e1⟩ : ∃ v f', f' < p ∧ f + o = v * p + f' :=
      ⟨(f + o) / p, (f + o) % p, Nat.mod_lt _ hp, by rw [mul_comm]; exact (Nat.div_add_mod _ p).symm⟩
    have q4 : (ρ + u + v) * p = ρ * p + u * p + v * p := by ring
    have q5 : (ρ + v) * p = ρ * p + v * p := by ring
    have g1 : a * P + ((ρ + u) * p + f) + o = (a * Mm r + (ρ + u + v)) * p + f' := by
      rw [add_mul (a * Mm r), m4]; omega
    have g2 : a * P + (ρ * p + f) + o = (a * Mm r + (ρ + v)) * p + f' := by
      rw [add_mul (a * Mm r), m4]; omega
    rw [g1, g2, hsplit hf', hsplit hf', ety _ (hin _ (by omega)), ety _ (hin _ (by omega)),
      allA (ρ + u + v) (by omega) (by omega)]
    congr 1
    rcases Nat.lt_or_ge (ρ + v) (ρ + u) with e2 | e2
    · exact (ρ2 _ (by omega) e2).symm
    · exact (allA _ e2 (by omega)).symm

/-- moving a window to a tile with the same context -/
theorem transport {H h J J' z L : ℕ} (hh : h ≤ H) (hN : z + L ≤ Mm r ^ H)
    (h1 : J * Mm r ^ (H - h) ≤ z + Mm r ^ (H - h)) (h2 : z + L ≤ (J + 2) * Mm r ^ (H - h))
    (hJ' : J' < Mm r ^ h) (t0 : D.E h false J' = D.E h false J)
    (tl : z < J * Mm r ^ (H - h) → 1 ≤ J' ∧ D.E h false (J' - 1) = D.E h false (J - 1))
    (tr : (J + 1) * Mm r ^ (H - h) < z + L → J' + 1 < Mm r ^ h ∧ D.E h false (J' + 1) = D.E h false (J + 1)) :
    ∃ z', z' + J * Mm r ^ (H - h) = z + J' * Mm r ^ (H - h) ∧ z' + L ≤ Mm r ^ H ∧
      ∀ o, o < L → D.E H false (z + o) = D.E H false (z' + o) := by
  have hP : 0 < Mm r ^ (H - h) := pow_pos Mm_pos _
  have hNP : Mm r ^ H = Mm r ^ h * Mm r ^ (H - h) := by rw [← pow_add]; congr 1; omega
  have hsplit : ∀ {j z}, z < Mm r ^ (H - h) →
      D.E H false (j * Mm r ^ (H - h) + z) = D.E (H - h) (D.E h false j) z := by
    intro j z hz
    have := E_split (D := D) h false (H - h) (j := j) hz
    rwa [show h + (H - h) = H by omega] at this
  set P := Mm r ^ (H - h)
  have m1 : (J + 1) * P = J * P + P := by ring
  have m2 : (J + 2) * P = J * P + 2 * P := by ring
  have hle : J * P ≤ z + J' * P := by
    by_cases h3 : z < J * P
    · have := Nat.mul_le_mul_right P (tl h3).1; omega
    · omega
  refine ⟨z + J' * P - J * P, by omega, ?_, fun o ho => ?_⟩
  · rw [hNP]
    by_cases h3 : (J + 1) * P < z + L
    · have := Nat.mul_le_mul_right P (tr h3).1
      rw [Nat.succ_eq_add_one] at this
      have e : (J' + 1 + 1) * P = J' * P + 2 * P := by ring
      omega
    · have := Nat.mul_le_mul_right P hJ'
      rw [Nat.succ_mul] at this; omega
  · rcases Nat.lt_or_ge (z + o) (J * P) with h3 | h3
    · obtain ⟨t1, t2⟩ := tl (by omega)
      have hJ1 : 1 ≤ J := by by_contra hc; have : J = 0 := by omega
                             subst this; omega
      obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', J' = j' + 1 := ⟨J' - 1, by omega⟩
      have n1 : (j + 1) * P = j * P + P := by ring
      have n2 : (j' + 1) * P = j' * P + P := by ring
      rw [show z + o = j * P + (z + o - j * P) by omega, hsplit (by omega),
        show z + (j' + 1) * P - (j + 1) * P + o = j' * P + (z + o - j * P) by omega, hsplit (by omega)]
      simp only [Nat.add_sub_cancel] at t2
      rw [t2]
    · rcases Nat.lt_or_ge (z + o) ((J + 1) * P) with h4 | h4
      · rw [show z + o = J * P + (z + o - J * P) by omega, hsplit (by omega),
          show z + J' * P - J * P + o = J' * P + (z + o - J * P) by omega, hsplit (by omega), t0]
      · obtain ⟨t1, t2⟩ := tr (by omega)
        have n2 : (J' + 1) * P = J' * P + P := by ring
        rw [show z + o = (J + 1) * P + (z + o - (J + 1) * P) by omega, hsplit (by omega),
          show z + J' * P - J * P + o = (J' + 1) * P + (z + o - (J + 1) * P) by omega,
          hsplit (by omega), t2]

variable (D)

noncomputable def GT (H : ℕ) : Finset ℕ :=
  {0, 4} ∪ (((univ : Finset (Bool × Bool × Bool)) ×ˢ Sel D) ×ˢ range 2).image fun x => Jp D x.1.1 x.1.2 x.2 H

variable {D}

theorem GT_card (H : ℕ) : (GT D H).card ≤ 434 * r := by
  have := D.r1
  have h1 := Sel_card (D := D)
  refine (card_union_le _ _).trans ((Nat.add_le_add card_le_two card_image_le).trans ?_)
  simp; omega

theorem GT_spec {H z L : ℕ} (hH : 1 ≤ H) (hL : 1 ≤ L) (hN : z + L ≤ Mm r ^ H) :
    ∃ z', z' + L ≤ Mm r ^ H ∧ (∀ o, o < L → D.E H false (z + o) = D.E H false (z' + o)) ∧
      ∃ g ∈ GT D H, z' ≤ g ∧ g < z' + L := by
  have hM := Mm_big D
  rcases Nat.lt_or_ge L 2 with h2 | h2
  · obtain rfl : L = 1 := by omega
    have hMN : Mm r ^ 1 ≤ Mm r ^ H := Nat.pow_le_pow_right (by omega) hH
    rw [pow_one] at hMN
    rcases h : D.E H false z with _ | _
    · refine ⟨0, by omega, fun o ho => ?_, 0, by simp [GT], le_rfl, by omega⟩
      obtain rfl : o = 0 := by omega
      rw [add_zero, h, E_zero]
    · refine ⟨4, by omega, fun o ho => ?_, 4, by simp [GT], le_rfl, by omega⟩
      obtain rfl : o = 0 := by omega
      obtain ⟨h', rfl⟩ : ∃ h', H = h' + 1 := ⟨H - 1, by omega⟩
      have := E_block (D := D) h' false (j := 0) (o := 4) (by omega)
      rw [Nat.zero_mul, Nat.zero_add, w_four] at this
      rw [add_zero, add_zero, h, this]
  set k := Nat.log (Mm r) (L / 2)
  have a1 : Mm r ^ k ≤ L / 2 := Nat.pow_log_le_self _ (by omega)
  have a2 : L / 2 < Mm r ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hk : k < H := by
    by_contra hc
    have := Nat.pow_le_pow_right (show 0 < Mm r by omega) (not_lt.1 hc)
    have : 0 < Mm r ^ H := pow_pos Mm_pos _
    omega
  obtain ⟨h, hh⟩ : ∃ h, H = h + k + 1 := ⟨H - k - 1, by omega⟩
  have e1 : H - h - 1 = k := by omega
  have e2 : H - h = k + 1 := by omega
  obtain ⟨J, s, z₁, s1, s2, s3, s4, s5, s6, s7, s8⟩ := select (D := D) (H := H) (h := h) (z := z) (L := L)
    (by omega) (by rw [e1]; omega) (by rw [e2]; omega) hN
  rw [e1] at s5 s6
  set P := Mm r ^ (H - h) with hP
  have hPk : P = Mm r * Mm r ^ k := by rw [hP, e2, pow_succ']
  -- the context
  obtain ⟨c, c0, c1, c2, c3⟩ : ∃ c : Bool × Bool × Bool, ¬ (c.1 = true ∧ c.2.2 = true) ∧
      c.2.1 = D.E h false J ∧ (z₁ < J * P → c.1 = D.E h false (J - 1)) ∧
      ((J + 1) * P < z₁ + L → c.2.2 = D.E h false (J + 1)) := by
    by_cases l1 : z₁ < J * P
    · by_cases l2 : (J + 1) * P < z₁ + L
      · refine ⟨(D.E h false (J - 1), D.E h false J, D.E h false (J + 1)), ?_, rfl, fun _ => rfl, fun _ => rfl⟩
        rintro ⟨x1, x2⟩
        have hJ1 : 1 ≤ J := by by_contra hc; have : J = 0 := by omega
                               subst this; omega
        have := E_no_bab (D := D) (h := h) (c := false) (fun _ => rfl) x1
        simp only at x2
        rw [show J - 1 + 2 = J + 1 by omega, x2] at this
        exact absurd this (by simp)
      · exact ⟨(D.E h false (J - 1), D.E h false J, false), by simp, rfl, fun _ => rfl, fun h => absurd h l2⟩
    · exact ⟨(false, D.E h false J, D.E h false (J + 1)), by simp, rfl, fun h => absurd h l1, fun _ => rfl⟩
  set ε := h % 2 with hε
  have hJJ := Jp_lt (D := D) c0 (ε := ε) s2 h
  set J' := Jp D c s ε h with hJ'
  have hctx : D.E h false J' = D.E h false J ∧
      (z₁ < J * P → 1 ≤ J' ∧ D.E h false (J' - 1) = D.E h false (J - 1)) ∧
      ((J + 1) * P < z₁ + L → J' + 1 < Mm r ^ h ∧ D.E h false (J' + 1) = D.E h false (J + 1)) := by
    rcases h with _ | h
    · have e3 : P = Mm r ^ H := by rw [hP]; rfl
      have hJ0 : J = 0 := by
        by_contra hc
        have h5 : 1 * P ≤ J * P := Nat.mul_le_mul_right P (by omega)
        have h6 : (J * Mm r + s) * Mm r ^ k = J * P + s * Mm r ^ k := by rw [hPk]; ring
        have h7 : (J * Mm r + s + 1) * Mm r ^ k = J * P + s * Mm r ^ k + Mm r ^ k := by rw [hPk]; ring
        have : 0 < Mm r ^ k := pow_pos Mm_pos _
        omega
      subst hJ0
      have : J' = 0 := rfl
      rw [this]
      exact ⟨rfl, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · obtain ⟨j1, j2, j3, j4, j5⟩ := Jp_ctx (D := D) c0 (s := s) (ε := ε) (h := h) s2 (by omega)
      exact ⟨by rw [hJ', j4, c1], fun h => ⟨j1, by rw [hJ', j3, c2 h]⟩, fun h => ⟨j2, by rw [hJ', j5, c3 h]⟩⟩
  obtain ⟨z', x1, x2, x3⟩ := transport (D := D) (h := h) (by omega) s3 s7 s8 hJJ hctx.1 hctx.2.1 hctx.2.2
  rw [← hP] at x1
  refine ⟨z', x2, fun o ho => (s4 o ho).trans (x3 o ho), Jp D c s ε H, ?_, ?_⟩
  · refine mem_union_right _ (mem_image.2 ⟨((c, s), ε), ?_, rfl⟩)
    simp [s1]; omega
  · have y1 := Jp_end (D := D) c0 (ε := ε) s2 (h + 1) k
    rw [show h + 1 + k = H by omega] at y1
    have y2 : Jp D c s ε (h + 1) = J' * Mm r + s := by
      simp only [Jp]; rw [if_pos (by omega)]
    rw [y2] at y1
    have y3 : (J' * Mm r + s) * Mm r ^ k = J' * P + s * Mm r ^ k := by rw [hPk]; ring
    have y4 : (J' * Mm r + s + 1) * Mm r ^ k = J' * P + s * Mm r ^ k + Mm r ^ k := by rw [hPk]; ring
    have y5 : (J * Mm r + s) * Mm r ^ k = J * P + s * Mm r ^ k := by rw [hPk]; ring
    have y6 : (J * Mm r + s + 1) * Mm r ^ k = J * P + s * Mm r ^ k + Mm r ^ k := by rw [hPk]; ring
    omega

theorem sub_Zs {H d n a k : ℕ} (ha : a + k ≤ n) :
    sub (Zs D H d n) a k = (List.range k).map fun o => zf D H d (a + o) := by
  have hlen : (Zs D H d n).length = n := by simp [Zs]
  apply List.ext_getElem?
  intro o
  by_cases ho : o < k
  · have h1 : a + o < n := by omega
    simp [sub, Zs, List.getElem?_take, List.getElem?_drop, ho, h1]
  · rw [List.getElem?_eq_none (by rw [sub_length (by omega)]; omega),
      List.getElem?_eq_none (by simp; omega)]

theorem gamma_low {H d n : ℕ} (hH : 1 ≤ H) (hd : 1 ≤ d) (hn : d * Mm r ^ H ≤ n) :
    gamma (Zs D H d n) ≤ 435 * (d * r) := by
  have hp : 0 < Mm r ^ H := pow_pos Mm_pos _
  have hlen : (Zs D H d n).length = n := by simp [Zs]
  let Γ : Finset ℕ := ((range d ×ˢ GT D H).image fun x => x.1 * Mm r ^ H + x.2) ∪
    (range d).image fun j => (j + 1) * Mm r ^ H
  have hΓ : IsAttractor (Zs D H d n) Γ := by
    intro w hw hi
    have hk := List.length_pos_iff.2 hw
    obtain ⟨a, ha, he⟩ := infix_pos hi
    rw [hlen] at ha
    set k := w.length
    have move : ∀ b, b + k ≤ n → (∀ o, o < k → zf D H d (a + o) = zf D H d (b + o)) →
        ((Zs D H d n).drop b).take k = w := by
      intro b hb h
      rw [← he, sub_Zs ha]
      refine (sub_Zs hb).trans (List.map_congr_left fun o ho => (h o (List.mem_range.1 ho)).symm)
    by_cases h1 : d * Mm r ^ H ≤ a
    · refine ⟨d * Mm r ^ H, move _ (by omega) fun o _ => ?_, d * Mm r ^ H, ?_, le_rfl, by omega⟩
      · unfold zf; rw [if_neg (by omega), if_neg (by omega)]
      · exact mem_union_right _ (mem_image.2 ⟨d - 1, mem_range.2 (by omega), by
          rw [Nat.sub_add_cancel hd]⟩)
    have h2 := Nat.div_add_mod a (Mm r ^ H)
    have h3 := Nat.mod_lt a hp
    have h4 : a / Mm r ^ H < d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    set j := a / Mm r ^ H
    set s := a % Mm r ^ H
    have h5 : (j + 1) * Mm r ^ H = Mm r ^ H * j + Mm r ^ H := by ring
    have h7 : j * Mm r ^ H = Mm r ^ H * j := mul_comm _ _
    by_cases h6 : s + k ≤ Mm r ^ H
    · obtain ⟨z', z1, z2, g, g1, g2, g3⟩ := GT_spec (D := D) hH hk h6
      have h8 := (Nat.mul_le_mul_right (Mm r ^ H) (Nat.succ_le_of_lt h4)).trans hn
      rw [Nat.succ_eq_add_one, h5] at h8
      refine ⟨j * Mm r ^ H + z', move _ (by omega) fun o ho => ?_, j * Mm r ^ H + g,
        mem_union_left _ (mem_image.2 ⟨(j, g), mem_product.2 ⟨mem_range.2 h4, g1⟩, rfl⟩), by omega, by omega⟩
      rw [show a + o = j * Mm r ^ H + (s + o) by omega, add_assoc, zf_copy h4 (by omega),
        zf_copy h4 (by omega), z2 o ho]
    · exact ⟨a, he, (j + 1) * Mm r ^ H, mem_union_right _ (mem_image.2 ⟨j, mem_range.2 h4, rfl⟩),
        by omega, by omega⟩
  refine (gamma_le hΓ).trans ((card_union_le _ _).trans ?_)
  have h1 : ((range d ×ˢ GT D H).image fun x => x.1 * Mm r ^ H + x.2).card ≤ d * (434 * r) :=
    card_image_le.trans (by rw [card_product, card_range]; exact Nat.mul_le_mul_left _ (GT_card H))
  have h2 : ((range d).image fun j => (j + 1) * Mm r ^ H).card ≤ d := card_image_le.trans (by simp)
  have h3 : d ≤ d * r := Nat.le_mul_of_pos_right d D.r1
  have h4 : d * (434 * r) = 434 * (d * r) := by ring
  omega

end Grammar.Low
