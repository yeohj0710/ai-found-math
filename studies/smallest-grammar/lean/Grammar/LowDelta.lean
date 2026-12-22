import Grammar.Copies
import Grammar.Measures

/-! # The substring complexity of the tight strings is `O(d)` -/

open Classical Finset

namespace Grammar.Low

variable {r : ℕ} (D : Two r)

/-- windows of types -/
def U (h m : ℕ) : Set (List Bool) := {v | ∃ t, v = (List.range m).map fun l => D.E h false (t + l)}

variable {D}

theorem U_card (h : ℕ) {m : ℕ} (hm : 1 ≤ m) (hM : m ≤ Mm r + 1) :
    ∃ F : Finset (List Bool), U D h m ⊆ F ∧ F.card ≤ 12 * m := by
  rcases h with _ | h
  · refine ⟨{(List.range m).map fun _ => false}, ?_, by simp; omega⟩
    rintro v ⟨t, rfl⟩
    exact mem_coe.2 (mem_singleton.2 rfl)
  let B : Bool → Bool → ℕ → List Bool := fun c₁ c₂ o => (List.range m).map fun l =>
    if o + l < Mm r then D.w c₁ (o + l) else D.w c₂ (o + l - Mm r)
  let A₁ : Finset (List Bool) := ((univ : Finset (Bool × Bool)) ×ˢ range m).image fun x =>
    B x.1.1 x.1.2 (Mm r - 1 - x.2)
  let A₂ : Finset (List Bool) := ((univ : Finset Bool) ×ˢ range (3 * m)).image fun x => B x.1 false x.2
  let A₃ : Finset (List Bool) := (range (m + 1)).image fun l₀ => (List.range m).map fun l => decide (l = l₀)
  have c1 : A₁.card ≤ 4 * m := card_image_le.trans (by simp)
  have c2 : A₂.card ≤ 6 * m := card_image_le.trans (by simp; omega)
  have c3 : A₃.card ≤ m + 1 := card_image_le.trans (by simp)
  refine ⟨A₁ ∪ (A₂ ∪ A₃), ?_, ?_⟩
  swap
  · have := card_union_le A₁ (A₂ ∪ A₃); have := card_union_le A₂ A₃; omega
  rintro v ⟨t, rfl⟩
  have hp : 0 < Mm r := Mm_pos
  obtain ⟨J, o, ho, rfl⟩ : ∃ J o, o < Mm r ∧ t = J * Mm r + o :=
    ⟨t / Mm r, t % Mm r, Nat.mod_lt _ hp, by rw [mul_comm]; exact (Nat.div_add_mod t _).symm⟩
  have e : ((List.range m).map fun l => D.E (h + 1) false (J * Mm r + o + l)) =
      B (D.E h false J) (D.E h false (J + 1)) o := by
    refine List.map_congr_left fun l hl => ?_
    have hl := List.mem_range.1 hl
    split_ifs with h1
    · rw [add_assoc, E_block h false h1]
    · rw [show J * Mm r + o + l = (J + 1) * Mm r + (o + l - Mm r) by rw [Nat.succ_mul]; omega,
        E_block h false (by omega)]
  rw [e]
  by_cases h1 : Mm r < o + m
  · refine mem_coe.2 (mem_union_left _ (mem_image.2 ⟨((D.E h false J, D.E h false (J + 1)), Mm r - 1 - o),
      mem_product.2 ⟨mem_univ _, mem_range.2 (by simp only; omega)⟩, ?_⟩))
    simp only; congr 1; omega
  have e2 : B (D.E h false J) (D.E h false (J + 1)) o = B (D.E h false J) false o := by
    refine List.map_congr_left fun l hl => ?_
    have hl := List.mem_range.1 hl
    rw [if_pos (by omega), if_pos (by omega)]
  rw [e2]
  refine mem_coe.2 (mem_union_right _ ?_)
  by_cases h2 : o < 3 * m
  · exact mem_union_left _ (mem_image.2 ⟨(_, o), mem_product.2 ⟨mem_univ _, mem_range.2 h2⟩, rfl⟩)
  refine mem_union_right _ ?_
  have uniq : ∀ l l', l < l' → l' < m → D.w (D.E h false J) (o + l) = true →
      D.w (D.E h false J) (o + l') = true → False := by
    intro l l' h3 h4 h5 h6
    rcases w_gap h5 h6 (by omega) with h7 | h7 <;> omega
  by_cases h3 : ∃ l₀, l₀ < m ∧ D.w (D.E h false J) (o + l₀) = true
  · obtain ⟨l₀, h4, h5⟩ := h3
    refine mem_image.2 ⟨l₀, mem_range.2 (by omega), List.map_congr_left fun l hl => ?_⟩
    have hl := List.mem_range.1 hl
    rw [if_pos (by omega)]
    by_cases h6 : l = l₀
    · subst h6; simp [h5]
    · rw [decide_eq_false h6]
      by_contra h7
      have h7 : D.w (D.E h false J) (o + l) = true := by
        rcases h8 : D.w (D.E h false J) (o + l) with _ | _
        · rw [h8] at h7; exact absurd rfl h7
        · rfl
      rcases lt_or_gt_of_ne h6 with h8 | h8
      · exact uniq l l₀ h8 h4 h7 h5
      · exact uniq l₀ l h8 hl h5 h7
  · refine mem_image.2 ⟨m, mem_range.2 (by omega), List.map_congr_left fun l hl => ?_⟩
    have hl := List.mem_range.1 hl
    rw [if_pos (by omega), decide_eq_false (by omega)]
    by_contra h7
    refine h3 ⟨l, hl, ?_⟩
    rcases h8 : D.w (D.E h false J) (o + l) with _ | _
    · rw [h8] at h7; exact absurd rfl h7
    · rfl

/-- windows of letters -/
theorem V_card {H k : ℕ} (hk : 1 ≤ k) (hkH : k < Mm r ^ H) :
    ∃ F : Finset (List Bool), U D H k ⊆ F ∧ F.card ≤ 36 * k := by
  have hM := Mm_big D
  set i := Nat.log (Mm r) k
  have h1 : Mm r ^ i ≤ k := Nat.pow_log_le_self _ (by omega)
  have h2 : k < Mm r ^ (i + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hi : i < H := (Nat.pow_lt_pow_iff_right (by omega : 1 < Mm r)).1 (h1.trans_lt hkH)
  have hp : 0 < Mm r ^ i := pow_pos Mm_pos _
  set p := Mm r ^ i with hpd
  have hq : k / p < Mm r := by
    rw [Nat.div_lt_iff_lt_mul hp, hpd, ← pow_succ']; exact h2
  obtain ⟨F, hF, hc⟩ := U_card (D := D) (H - i) (m := k / p + 2) (Nat.le_add_left 1 _)
    (Nat.succ_le_succ hq)
  refine ⟨(range p ×ˢ F).image fun x => (List.range k).map fun l =>
    D.E i (x.2.getD ((x.1 + l) / p) false) ((x.1 + l) % p), ?_, ?_⟩
  · rintro v ⟨s, rfl⟩
    refine mem_coe.2 (mem_image.2 ⟨(s % p, (List.range (k / p + 2)).map fun l => D.E (H - i) false (s / p + l)),
      mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ hp), hF ⟨_, rfl⟩⟩, ?_⟩)
    refine List.map_congr_left fun l hl => ?_
    have hl := List.mem_range.1 hl
    have h3 : (s % p + l) / p < k / p + 2 := by
      have h4 := Nat.mod_lt s hp
      have h5 := Nat.lt_div_mul_add (a := k) hp
      rw [Nat.div_lt_iff_lt_mul hp, add_mul]; omega
    simp only
    have h6 : ((List.range (k / p + 2)).map fun l => D.E (H - i) false (s / p + l)).getD
        ((s % p + l) / p) false = D.E (H - i) false (s / p + (s % p + l) / p) := by
      simp [List.getD_eq_getElem?_getD, h3]
    rw [h6, ← E_split (H - i) false i (Nat.mod_lt _ hp), Nat.sub_add_cancel hi.le]
    congr 1
    have h7 := Nat.div_add_mod s p
    have h8 := Nat.div_add_mod (s % p + l) p
    rw [← hpd, add_mul, mul_comm (s / p), mul_comm ((s % p + l) / p)]
    omega
  · refine card_image_le.trans ?_
    rw [card_product, card_range]
    have h3 : p * (k / p) ≤ k := Nat.mul_div_le _ _
    calc p * F.card ≤ p * (12 * (k / p + 2)) := Nat.mul_le_mul_left _ hc
      _ = 12 * (p * (k / p)) + 24 * p := by ring
      _ ≤ 36 * k := by omega

theorem distinct_low {H d n k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    distinct (Zs D H d n) k ≤ 38 * (d * k) := by
  have hp : 0 < Mm r ^ H := pow_pos Mm_pos _
  set N := Mm r ^ H with hN
  let W : ℕ → List ℕ := fun a => (List.range k).map fun o => zf D H d (a + o)
  obtain ⟨F, hF, hFc⟩ : ∃ F : Finset (List Bool), (∀ s, s + k ≤ N →
      ((List.range k).map fun l => D.E H false (s + l)) ∈ F) ∧ F.card ≤ 36 * k := by
    by_cases h : k < N
    · obtain ⟨F, h1, h2⟩ := V_card (D := D) hk h
      exact ⟨F, fun s _ => h1 ⟨s, rfl⟩, h2⟩
    · refine ⟨{(List.range k).map fun l => D.E H false (0 + l)}, fun s hs => ?_, by simp; omega⟩
      rw [mem_singleton, show s = 0 by omega]
  let C : Finset (List ℕ) := ((range d ×ˢ range k).image fun x => W ((x.1 + 1) * N - 1 - x.2)) ∪
    ({W (d * N)} ∪ (range d ×ˢ F).image fun x => x.2.map (lt x.1))
  have hC : C.card ≤ 38 * (d * k) := by
    have h1 : ((range d ×ˢ range k).image fun x => W ((x.1 + 1) * N - 1 - x.2)).card ≤ d * k :=
      card_image_le.trans (by simp)
    have h2 : ((range d ×ˢ F).image fun x => x.2.map (lt x.1)).card ≤ d * (36 * k) :=
      card_image_le.trans (by rw [card_product, card_range]; exact Nat.mul_le_mul_left _ hFc)
    have h3 := card_union_le ({W (d * N)} : Finset (List ℕ)) ((range d ×ˢ F).image fun x => x.2.map (lt x.1))
    have h4 := card_union_le ((range d ×ˢ range k).image fun x => W ((x.1 + 1) * N - 1 - x.2))
      ({W (d * N)} ∪ (range d ×ˢ F).image fun x => x.2.map (lt x.1))
    rw [card_singleton] at h3
    have h5 : 1 ≤ d * k := Nat.mul_pos hd hk
    have h6 : d * (36 * k) = 36 * (d * k) := by ring
    show (_ ∪ (_ ∪ _) : Finset (List ℕ)).card ≤ _
    omega
  refine le_trans ?_ hC
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (finite_toSet _)
  rintro w ⟨hw, hwk⟩
  obtain ⟨a, ha, he⟩ := infix_pos hw
  rw [hwk] at ha he
  rw [← he]
  have hlen : (Zs D H d n).length = n := by simp [Zs]
  rw [hlen] at ha
  have e : sub (Zs D H d n) a k = W a := by
    apply List.ext_getElem?
    intro o
    by_cases ho : o < k
    · have h1 : a + o < n := by omega
      simp [sub, Zs, W, List.getElem?_take, List.getElem?_drop, ho, h1]
    · rw [List.getElem?_eq_none (by rw [sub_length (by omega)]; omega),
        List.getElem?_eq_none (by simp [W]; omega)]
  rw [e]
  refine mem_coe.2 ?_
  by_cases h1 : d * N ≤ a
  · refine mem_union_right _ (mem_union_left _ (mem_singleton.2 (List.map_congr_left fun o _ => ?_)))
    unfold zf; rw [← hN, if_neg (by omega), if_neg (by omega)]
  have h2 := Nat.div_add_mod a N
  have h3 := Nat.mod_lt a hp
  have h4 : a / N < d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  set j := a / N
  set s := a % N
  have h5 : (j + 1) * N = N * j + N := by ring
  by_cases h6 : s + k ≤ N
  · refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(j, _), mem_product.2
      ⟨mem_range.2 h4, hF s h6⟩, ?_⟩))
    simp only [List.map_map]
    refine List.map_congr_left fun o ho => ?_
    have ho := List.mem_range.1 ho
    simp only [Function.comp]
    rw [← zf_copy h4 (show s + o < Mm r ^ H by omega)]
    congr 1; rw [← hN, mul_comm]; omega
  · refine mem_union_left _ (mem_image.2 ⟨(j, N - 1 - s), mem_product.2
      ⟨mem_range.2 h4, mem_range.2 (by simp only; omega)⟩, ?_⟩)
    simp only; congr 1; omega

theorem delta_low {H d n : ℕ} (hd : 1 ≤ d) : delta (Zs D H d n) ≤ 38 * d := by
  refine ciSup_le fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [div_le_iff₀ (by exact_mod_cast hk)]
  have := distinct_low (D := D) (H := H) (n := n) hd hk
  calc ((distinct (Zs D H d n) k : ℕ) : ℝ) ≤ ((38 * (d * k) : ℕ) : ℝ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

/-- at least `d` letters -/
theorem delta_ge {H d n : ℕ} (hn : d * Mm r ^ H ≤ n) : (d : ℝ) ≤ delta (Zs D H d n) := by
  have hp : 0 < Mm r ^ H := pow_pos Mm_pos _
  have h1 : d ≤ distinct (Zs D H d n) 1 := by
    have h2 : ((range d).image fun j => [lt j false]).card = d := by
      rw [card_image_of_injective, card_range]
      intro j j' h
      have : lt j false = lt j' false := by simpa using h
      rw [← lt_div j false, this, lt_div]
    refine le_trans (le_of_eq h2.symm) ?_
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (factors_finite _ one_pos)
    intro w hw
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hw)
    refine ⟨List.IsInfix.trans ?_ (copy_infix (D := D) (mem_range.1 hj) hn), rfl⟩
    have hm : lt j false ∈ (List.range (Mm r ^ H)).map fun o => lt j (D.E H false o) :=
      List.mem_map.2 ⟨0, List.mem_range.2 hp, by rw [E_zero]⟩
    obtain ⟨a, b, h⟩ := List.append_of_mem hm
    exact ⟨a, b, by rw [h]; simp⟩
  have h3 := distinct_delta (Zs D H d n) one_pos
  rw [Nat.cast_one, mul_one] at h3
  exact le_trans (by exact_mod_cast h1) h3

end Grammar.Low
