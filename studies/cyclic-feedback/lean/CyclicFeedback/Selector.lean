import CyclicFeedback.Jumps

/-! Translation and the averaged count. -/

open Finset
set_option linter.all false
namespace CyclicFeedback
variable {d : ℕ} {F : (Fin d → ℕ) → ℕ} {T : ℕ → ℕ} {m : ℕ} {ω : Fin (2*d) → Fin 16}
lemma ij_le (j : ℕ) : ij ω j ≤ 2*d := Nat.findGreatest_le _
lemma Y_ge (hF : Monotone F) {i i' : ℕ} (h : i ≤ i') (z : ℕ) : Y F ω m i' z ≤ Y F ω m i z := by
  induction i', h using Nat.le_induction with
  | base => exact le_rfl
  | succ u h ih => exact (Y_succ hF u z).trans ih
/-- shifting the final list to the right passes the list of stage `ij j` -/
lemma Y_translate (hF : Monotone F) {j z : ℕ} (hj : 1 ≤ j) (hz : z ≤ d) : Y F ω m (ij ω j) z ≤ Y F ω (m + DD d (j+1)) (2*d) z := by
  refine hF fun u => ?_
  have hu := u.2
  show mk ω m (ij ω j) (z+u+1) ≤ mk ω (m + DD d (j+1)) (2*d) (z+u+1)
  unfold mk
  rw [if_pos (show z+u.1+1 ≤ 2*d by omega)]
  split_ifs with h
  · omega
  · have h1 : ¬ st ω (z+u.1+1) ≤ j := Nat.findGreatest_is_greatest (P := fun t => st ω t ≤ j) (n := 2*d) (not_le.1 h) (by omega)
    have := DD_anti (d := d) (show j+1 ≤ st ω (z+u.1+1) by omega)
    omega
lemma sum_shift (f : ℕ → ℕ) (a n s k : ℕ) (hf : ∀ x, f x ≤ k) : ∑ x ∈ range n, f (a + x + s) ≤ ∑ x ∈ range n, f (a + x) + s * k := by
  have h1 : ∑ x ∈ range n, f (a + x + s) ≤ ∑ x ∈ range (s+n), f (a + x) := by
    rw [sum_range_add]
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => by congr 1; ring)) (Nat.le_add_left _ _)
  refine h1.trans ?_
  rw [add_comm s n, sum_range_add]
  refine Nat.add_le_add_left ?_ _
  refine (sum_le_sum fun x _ => hf _).trans ?_
  rw [sum_const, card_range, smul_eq_mul]
/-- the marks `m` -/
def MM (d : ℕ) : Finset ℕ := (range (DD d 1)).map (addLeftEmbedding (DD d 1 + 1))
lemma mem_MM : m ∈ MM d ↔ DD d 1 < m ∧ m ≤ 2 * DD d 1 := by
  unfold MM; rw [mem_map]; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_range] at hx; simp only [addLeftEmbedding_apply]; omega
  · intro h; exact ⟨m - (DD d 1 + 1), mem_range.2 (by omega), by simp only [addLeftEmbedding_apply]; omega⟩
lemma sum_diff (hF : Sel d F) {j z : ℕ} (hj : 1 ≤ j) (hz : z ≤ d) :
    ∑ m ∈ MM d, (Y F ω m (ij ω j) z - Y F ω m (2*d) z) ≤ DD d (j+1) * (2 * DD d 1) := by
  unfold MM; rw [sum_map]; simp only [addLeftEmbedding_apply]
  have h := sum_shift (fun m => Y F ω m (2*d) z) (DD d 1 + 1) (DD d 1) (DD d (j+1)) (2 * DD d 1) (fun x => hF.bdd _)
  have h2 : ∑ x ∈ range (DD d 1), (Y F ω (DD d 1 + 1 + x) (ij ω j) z - Y F ω (DD d 1 + 1 + x) (2*d) z) + ∑ x ∈ range (DD d 1), Y F ω (DD d 1 + 1 + x) (2*d) z ≤
      ∑ x ∈ range (DD d 1), Y F ω (DD d 1 + 1 + x + DD d (j+1)) (2*d) z := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [Nat.sub_add_cancel (Y_ge hF.mono (ij_le j) z)]
    exact Y_translate hF.mono hj hz
  omega
/-- the change at threshold `t`, summed over all `t` -/
lemma sum_EE (hF : Monotone F) {j : ℕ} (hj : 1 ≤ j) (hm : DD d j ≤ m) :
    ∑ t ∈ Ioc (DD d j / 2) (DD d j), EE F (fun _ => t) m ω j ≤ ∑ z ∈ range (d+1), (Y F ω m (ij ω j) z - Y F ω m (2*d) z) := by
  have h1 : ∀ t, EE F (fun _ => t) m ω j ≤ ∑ z ∈ range (d+1), if Y F ω m (2*d) z ≤ m - t ∧ m - t < Y F ω m (ij ω j) z then 1 else 0 := by
    intro t
    unfold EE W
    rw [if_neg (by omega), if_neg (by omega), ← card_sdiff_of_subset]
    · rw [← card_filter]
      refine card_le_card fun z hz => ?_
      rw [mem_sdiff, mem_filter, mem_filter, not_and] at hz
      rw [mem_filter]
      exact ⟨hz.1.1, hz.1.2, not_le.1 (hz.2 hz.1.1)⟩
    · intro z hz
      rw [mem_filter] at hz ⊢
      exact ⟨hz.1, (Y_ge hF (ij_le j) z).trans hz.2⟩
  refine (sum_le_sum fun t _ => h1 t).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [← card_filter, ← Nat.card_Ico]
  refine card_le_card_of_injOn (fun t => m - t) ?_ ?_
  · intro t ht
    rw [mem_coe, mem_filter] at ht
    rw [mem_coe, mem_Ico]; exact ht.2
  · intro a ha b hb hab
    rw [mem_coe, mem_filter, mem_Ioc] at ha hb
    simp only at hab; omega
lemma choose_T (hF : Sel d F) (hm : DD d 1 < m) : ∃ T, Thresh d T ∧ ∀ j, 1 ≤ j → j ≤ LL d →
    DD d j * ∑ ω, EE F T m ω j ≤ 2 * ∑ ω : Fin (2*d) → Fin 16, ∑ z ∈ range (d+1), (Y F ω m (ij ω j) z - Y F ω m (2*d) z) := by
  have h : ∀ j, ∃ t, 1 ≤ j → j ≤ LL d → (DD d j < 2 * t ∧ t ≤ DD d j) ∧
      DD d j * ∑ ω, EE F (fun _ => t) m ω j ≤ 2 * ∑ ω : Fin (2*d) → Fin 16, ∑ z ∈ range (d+1), (Y F ω m (ij ω j) z - Y F ω m (2*d) z) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ LL d
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
    have hp := DD_pos (d := d) j
    have hD := DD_anti (d := d) hj.1
    obtain ⟨t, ht, hmin⟩ := exists_min_image (Ioc (DD d j / 2) (DD d j)) (fun t => ∑ ω, EE F (fun _ => t) m ω j) ⟨DD d j, mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨t, fun _ _ => ⟨by rw [mem_Ioc] at ht; omega, ?_⟩⟩
    have h1 : (Ioc (DD d j / 2) (DD d j)).card * ∑ ω, EE F (fun _ => t) m ω j ≤ ∑ t ∈ Ioc (DD d j / 2) (DD d j), ∑ ω, EE F (fun _ => t) m ω j := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hmin
    rw [sum_comm, Nat.card_Ioc] at h1
    have h2 := h1.trans (sum_le_sum fun ω _ => sum_EE (ω := ω) hF.mono hj.1 (hD.trans hm.le))
    refine le_trans ?_ (Nat.mul_le_mul_left 2 h2)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  choose T hT using h
  exact ⟨T, fun j h1 h2 => (hT j h1 h2).1, fun j h1 h2 => (hT j h1 h2).2⟩
lemma arith {d D N X J L B : ℕ} (hd : 0 < d) (hB : B = L^4) (hL : 256 ≤ L) (hdL : d ≤ L)
    (h1 : 15 * (D * N * d) ≤ 15 * J + D * (2 * d * N) + 15 * ((2*d+1) * X)) (h2 : B * X ≤ L * (4 * N * (d+1) * D)) : D * N * d ≤ 2 * J := by
  have hBpos : 0 < B := by rw [hB]; positivity
  have key : 30 * ((2*d+1) * X) ≤ 11 * (D * N * d) := by
    refine Nat.le_of_mul_le_mul_left ?_ hBpos
    calc B * (30 * ((2*d+1) * X)) = 30 * (2*d+1) * (B * X) := by ring
      _ ≤ 30 * (2*d+1) * (L * (4 * N * (d+1) * D)) := Nat.mul_le_mul_left _ h2
      _ = 120 * ((2*d+1) * (d+1)) * (L * (N * D)) := by ring
      _ ≤ 120 * (6 * (d * d)) * (L * (N * D)) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_); nlinarith
      _ = (720 * d) * L * (D * N * d) := by ring
      _ ≤ (11 * L^3) * L * (D * N * d) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
          have : 256 * 256 ≤ L * L := Nat.mul_le_mul hL hL
          calc 720 * d ≤ 720 * L := Nat.mul_le_mul_left _ hdL
            _ ≤ (11 * (L * L)) * L := Nat.mul_le_mul_right _ (by omega)
            _ = 11 * L^3 := by ring
      _ = B * (11 * (D * N * d)) := by rw [hB]; ring
  have e : D * (2 * d * N) = 2 * (D * N * d) := by ring
  rw [e] at h1; omega
/-- **Lemma 3**, with the average written as a sum over all `m` and all choices `ω`. -/
theorem many_jumps (hd : 0 < d) (hF : Sel d F) :
    DD d 1 * Fintype.card (Fin (2*d) → Fin 16) * d ≤ 2 * ∑ m ∈ MM d, ∑ ω, (JJ F m ω).card := by
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (Fin (2*d) → Fin 16) := ⟨_, rfl⟩
  have h : ∀ m, ∃ T, m ∈ MM d → Thresh d T ∧ ∀ j, 1 ≤ j → j ≤ LL d →
      DD d j * ∑ ω, EE F T m ω j ≤ 2 * ∑ ω : Fin (2*d) → Fin 16, ∑ z ∈ range (d+1), (Y F ω m (ij ω j) z - Y F ω m (2*d) z) := by
    intro m
    by_cases hm : m ∈ MM d
    · obtain ⟨T, hT⟩ := choose_T hF (mem_MM.1 hm).1; exact ⟨T, fun _ => hT⟩
    · exact ⟨fun _ => 0, fun h => absurd h hm⟩
  choose T hT using h
  have cM : (MM d).card = DD d 1 := by unfold MM; rw [card_map, card_range]
  -- one mark
  have one : ∀ m ∈ MM d, 15 * (N * d) ≤ 15 * ∑ ω, (JJ F m ω).card + 2 * d * N + 15 * ((2*d+1) * ∑ ω, SS F (T m) m ω) := by
    intro m hm
    obtain ⟨m1, m2⟩ := mem_MM.1 hm
    have a : ∑ ω : Fin (2*d) → Fin 16, d ≤ ∑ ω : Fin (2*d) → Fin 16, ((JJ F m ω).card + ∑ n ∈ range (2*d), VV F (T m) m ω n + (2*d+1) * SS F (T m) m ω) :=
      sum_le_sum fun ω _ => count_jumps (ω := ω) hd hF (hT m hm).1 m1 m2
    rw [sum_const, card_univ, ← hN, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_comm (s := (univ : Finset (Fin (2*d) → Fin 16))) (t := range (2*d)) (f := fun ω n => VV F (T m) m ω n), ← mul_sum] at a
    have b : 15 * ∑ n ∈ range (2*d), ∑ ω, VV F (T m) m ω n ≤ 2 * d * N := by
      rw [mul_sum]
      refine (sum_le_sum fun n hn => sum_VV hd hF.mono (hT m hm).1 (hF.diag m (by omega) m2) m1 n (mem_range.1 hn)).trans ?_
      rw [sum_const, card_range, smul_eq_mul, hN]
    omega
  have tot : ∑ m ∈ MM d, 15 * (N * d) ≤ ∑ m ∈ MM d, (15 * ∑ ω, (JJ F m ω).card + 2 * d * N + 15 * ((2*d+1) * ∑ ω, SS F (T m) m ω)) := sum_le_sum one
  rw [sum_const, cM, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, cM, smul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum] at tot
  have err : BB d * ∑ m ∈ MM d, ∑ ω, SS F (T m) m ω ≤ LL d * (4 * N * (d+1) * DD d 1) := by
    have e : ∑ m ∈ MM d, ∑ ω, SS F (T m) m ω = ∑ j ∈ Icc 1 (LL d), ∑ m ∈ MM d, ∑ ω, EE F (T m) m ω j := by
      unfold SS
      exact (sum_congr rfl fun m _ => sum_comm).trans sum_comm
    rw [e, mul_sum]
    have : ∀ j ∈ Icc 1 (LL d), BB d * ∑ m ∈ MM d, ∑ ω, EE F (T m) m ω j ≤ 4 * N * (d+1) * DD d 1 := by
      intro j hj
      rw [mem_Icc] at hj
      refine Nat.le_of_mul_le_mul_left ?_ (DD_pos (d := d) (j+1))
      rw [← mul_assoc, mul_comm (DD d (j+1)) (BB d), ← DD_step hj.2, mul_sum]
      refine (sum_le_sum fun m hm => (hT m hm).2 j hj.1 hj.2).trans ?_
      rw [← mul_sum, sum_comm]
      have : ∀ ω : Fin (2*d) → Fin 16, ∑ m ∈ MM d, ∑ z ∈ range (d+1), (Y F ω m (ij ω j) z - Y F ω m (2*d) z) ≤ (d+1) * (DD d (j+1) * (2 * DD d 1)) := by
        intro ω
        rw [sum_comm]
        refine (sum_le_sum fun z hz => sum_diff hF hj.1 (by rw [mem_range] at hz; omega)).trans ?_
        rw [sum_const, card_range, smul_eq_mul]
      refine (Nat.mul_le_mul_left 2 (sum_le_sum fun ω _ => this ω)).trans (le_of_eq ?_)
      rw [sum_const, card_univ, ← hN, smul_eq_mul]; ring
    refine (sum_le_sum this).trans ?_
    rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  rw [← hN]
  have hL : 256 ≤ LL d := by
    unfold LL
    calc 256 = 16^2 := by norm_num
      _ ≤ 16^(2*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdL : d ≤ LL d := by
    unfold LL
    have : 2*d < 16^(2*d) := Nat.lt_pow_self (by norm_num)
    omega
  exact arith hd rfl hL hdL (by rw [← mul_assoc] at tot ⊢; rw [← mul_assoc] at tot; linarith) err
end CyclicFeedback
