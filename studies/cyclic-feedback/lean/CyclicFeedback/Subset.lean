import CyclicFeedback.Selector

/-! The count of output changes for every retained subset of the marks (section 4). -/

open Finset
set_option linter.all false
namespace CyclicFeedback
variable {d : ℕ} {F : (Fin d → ℕ) → ℕ} {T : ℕ → ℕ} {m : ℕ} {ω : Fin (2*d) → Fin 16}
/-- a monotone choice that is exact only at the marks in `Q` -/
structure SelQ (d : ℕ) (F : (Fin d → ℕ) → ℕ) (Q : Finset ℕ) : Prop where
  mono : Monotone F
  diag : ∀ a ∈ Q, F (fun _ => a) = a
  low : ∀ a, 1 ≤ a → a ≤ 2 * DD d 1 → F (fun _ => a) ≤ a
  bdd : ∀ x, F x ≤ 2 * DD d 1
lemma W_lastQ {Q : Finset ℕ} (hd : 0 < d) (hF : SelQ d F Q) (hT : Thresh d T) (hm1 : DD d 1 < m) (hm2 : m ≤ 2 * DD d 1) :
    W F T ω m (2*d) (bb ω (2*d)) = d+1 := by
  have hb : bb ω (2*d) = st ω (2*d) := by unfold bb; rw [if_neg (by omega)]
  rw [hb]
  have hs := st_pos (ω := ω) (2*d)
  have hL : st ω (2*d) ≤ LL d := by rw [← hb]; exact bb_le _
  unfold W; rw [if_neg (by omega)]
  rw [filter_true_of_mem, card_range]
  intro z hz
  rw [mem_range] at hz
  have hD : DD d (st ω (2*d)) ≤ DD d 1 := DD_anti hs
  have hp := DD_pos (d := d) (st ω (2*d))
  have : Y F ω m (2*d) z ≤ F fun _ => m - DD d (st ω (2*d)) := by
    refine hF.mono fun j => ?_
    have hj := j.2
    show mk ω m (2*d) (z+j+1) ≤ _
    refine (mk_mono (show z+j.1+1 ≤ 2*d by omega)).trans ?_
    unfold mk; rw [if_pos le_rfl]
  have := hF.low (m - DD d (st ω (2*d))) (by omega) (by omega)
  have := (hT _ hs hL).2
  omega
/-- the deterministic part of Lemma 3 -/
theorem count_jumpsQ {Q : Finset ℕ} (hd : 0 < d) (hF : SelQ d F Q) (hmQ : m ∈ Q) (hT : Thresh d T) (hm1 : DD d 1 < m) (hm2 : m ≤ 2 * DD d 1) :
    d ≤ (JJ F m ω).card + ∑ n ∈ range (2*d), VV F T m ω n + (2*d+1) * SS F T m ω := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, w = fun n => W F T ω m (2*d) (bb ω n) := ⟨_, rfl⟩
  have hw' : ∀ n, w n = W F T ω m (2*d) (bb ω n) := fun n => by rw [hw]
  have mon : ∀ n, n < 2*d → w n ≤ w (n+1) := by
    intro n hn; rw [hw', hw']
    exact W_mono hd hT _ (bb_mono_succ hn).2 (bb_le _)
  have h0 : w 0 ≤ SS F T m ω := by
    rw [hw']
    obtain ⟨h1, _⟩ := bb_mono_succ (ω := ω) (show 0 < 2*d by omega)
    have := le_SS (F := F) (T := T) (m := m) (ω := ω) (bb_le (ω := ω) 0)
    by_cases h : bb ω 0 = 0
    · rw [h]; simp [W]
    have e : ij ω (bb ω 0) = 0 := by
      refine ij_eq (by omega) (by rw [st_zero]; omega) fun _ => ?_
      rw [h1] at h ⊢; omega
    rw [e, W_zero hd hT (hF.diag m hmQ) hm1 ω (bb_le _)] at this
    omega
  have tel : ∀ n, n ≤ 2*d → w n ≤ ((range n).filter fun n => w n < w (n+1)).card + ∑ n ∈ range n, VV F T m ω n + (n+1) * SS F T m ω := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      have hi := incr (m := m) (ω := ω) hd hF.mono hT (show n < 2*d by omega)
      rw [← hw', ← hw'] at hi
      rw [range_add_one, filter_insert, sum_insert notMem_range_self]
      have e : (n+1+1) * SS F T m ω = (n+1) * SS F T m ω + SS F T m ω := by ring
      rw [e]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]; omega
      · omega
  have last : w (2*d) = d+1 := by rw [hw']; exact W_lastQ hd hF hT hm1 hm2
  have mono' : ∀ a b, a ≤ b → b ≤ 2*d → w a ≤ w b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ b h ih => intro hb; exact (ih (by omega)).trans (mon b (by omega))
  have hP : ((range (2*d)).filter fun n => w n < w (n+1)).card ≤ (JJ F m ω).card + 1 := by
    have : ((range (2*d)).filter fun n => w n < w (n+1)).card ≤ (insert 0 ((JJ F m ω).image Nat.succ)).card := by
      refine card_le_card_of_injOn w ?_ ?_
      · intro n hn
        rw [mem_coe, mem_filter, mem_range] at hn
        by_cases h : w n = 0
        · rw [h]; exact mem_insert_self _ _
        refine mem_insert_of_mem (mem_image.2 ⟨w n - 1, ?_, by omega⟩)
        have hle : w (n+1) ≤ d+1 := by rw [← last]; exact mono' _ _ (by omega) le_rfl
        have hb0 : bb ω n ≠ 0 := by intro h'; apply h; rw [hw', h']; simp [W]
        have i1 := (W_lt_iff (T := T) (ω := ω) (m := m) hF.mono (i := 2*d) (j := bb ω n) (z := w n - 1) (by omega) (by omega)).1 (by rw [← hw']; omega)
        have i2 := (W_lt_iff (T := T) (ω := ω) (m := m) hF.mono (i := 2*d) (j := bb ω n) (z := w n) (by omega) (by omega)).not.1 (by rw [← hw']; omega)
        unfold JJ
        rw [mem_filter, mem_range, show w n - 1 + 1 = w n by omega]
        exact ⟨by omega, by omega⟩
      · intro a ha b hb hab
        rw [mem_coe, mem_filter, mem_range] at ha hb
        rcases lt_trichotomy a b with h | h | h
        · have := mono' (a+1) b (by omega) (by omega); omega
        · exact h
        · have := mono' (b+1) a (by omega) (by omega); omega
    exact this.trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  have := tel (2*d) le_rfl
  rw [last] at this
  omega
variable {Q : Finset ℕ}
lemma sum_diffQ (hF : SelQ d F Q) {j z : ℕ} (hj : 1 ≤ j) (hz : z ≤ d) :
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
lemma sum_EEQ (hF : Monotone F) {j : ℕ} (hj : 1 ≤ j) (hm : DD d j ≤ m) :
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
lemma choose_TQ (hF : SelQ d F Q) (hm : DD d 1 < m) : ∃ T, Thresh d T ∧ ∀ j, 1 ≤ j → j ≤ LL d →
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
    have h2 := h1.trans (sum_le_sum fun ω _ => sum_EEQ (ω := ω) hF.mono hj.1 (hD.trans hm.le))
    refine le_trans ?_ (Nat.mul_le_mul_left 2 h2)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  choose T hT using h
  exact ⟨T, fun j h1 h2 => (hT j h1 h2).1, fun j h1 h2 => (hT j h1 h2).2⟩
lemma arithQ {d D N X J L B q : ℕ} (hd : 0 < d) (hB : B = L^4) (hL : 256 ≤ L) (hdL : d ≤ L) (hq : D ≤ d * q)
    (h1 : 15 * (q * N * d) ≤ 15 * J + q * (2 * d * N) + 15 * ((2*d+1) * X)) (h2 : B * X ≤ L * (4 * N * (d+1) * D)) : q * N * d ≤ 2 * J := by
  have hBpos : 0 < B := by rw [hB]; positivity
  have key : 30 * ((2*d+1) * X) ≤ 11 * (q * N * d) := by
    refine Nat.le_of_mul_le_mul_left ?_ hBpos
    calc B * (30 * ((2*d+1) * X)) = 30 * (2*d+1) * (B * X) := by ring
      _ ≤ 30 * (2*d+1) * (L * (4 * N * (d+1) * D)) := Nat.mul_le_mul_left _ h2
      _ ≤ 30 * (2*d+1) * (L * (4 * N * (d+1) * (d * q))) := by gcongr
      _ = 120 * ((2*d+1) * (d+1)) * (L * (q * N * d)) := by ring
      _ ≤ 120 * (6 * (d * d)) * (L * (q * N * d)) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_); nlinarith
      _ = (720 * (d * d)) * L * (q * N * d) := by ring
      _ ≤ (11 * L^3) * L * (q * N * d) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
          calc 720 * (d * d) ≤ (11 * L) * (L * L) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hdL hdL)
            _ = 11 * L^3 := by ring
      _ = B * (11 * (q * N * d)) := by rw [hB]; ring
  have e : q * (2 * d * N) = 2 * (q * N * d) := by ring
  rw [e] at h1; omega
/-- Lemma 3 for a subset `Q` of the marks that is not too small. -/
theorem many_jumpsQ {Q : Finset ℕ} (hd : 0 < d) (hF : SelQ d F Q) (hQ : Q ⊆ MM d) (hq : DD d 1 ≤ d * Q.card) :
    Q.card * Fintype.card (Fin (2*d) → Fin 16) * d ≤ 2 * ∑ m ∈ Q, ∑ ω, (JJ F m ω).card := by
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (Fin (2*d) → Fin 16) := ⟨_, rfl⟩
  have h : ∀ m, ∃ T, m ∈ MM d → Thresh d T ∧ ∀ j, 1 ≤ j → j ≤ LL d →
      DD d j * ∑ ω, EE F T m ω j ≤ 2 * ∑ ω : Fin (2*d) → Fin 16, ∑ z ∈ range (d+1), (Y F ω m (ij ω j) z - Y F ω m (2*d) z) := by
    intro m
    by_cases hm : m ∈ MM d
    · obtain ⟨T, hT⟩ := choose_TQ hF (mem_MM.1 hm).1; exact ⟨T, fun _ => hT⟩
    · exact ⟨fun _ => 0, fun h => absurd h hm⟩
  choose T hT using h
  have cM : (MM d).card = DD d 1 := by unfold MM; rw [card_map, card_range]
  -- one mark
  have one : ∀ m ∈ Q, 15 * (N * d) ≤ 15 * ∑ ω, (JJ F m ω).card + 2 * d * N + 15 * ((2*d+1) * ∑ ω, SS F (T m) m ω) := by
    intro m hmQ
    have hm := hQ hmQ
    obtain ⟨m1, m2⟩ := mem_MM.1 hm
    have a : ∑ ω : Fin (2*d) → Fin 16, d ≤ ∑ ω : Fin (2*d) → Fin 16, ((JJ F m ω).card + ∑ n ∈ range (2*d), VV F (T m) m ω n + (2*d+1) * SS F (T m) m ω) :=
      sum_le_sum fun ω _ => count_jumpsQ (ω := ω) hd hF hmQ (hT m hm).1 m1 m2
    rw [sum_const, card_univ, ← hN, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_comm (s := (univ : Finset (Fin (2*d) → Fin 16))) (t := range (2*d)) (f := fun ω n => VV F (T m) m ω n), ← mul_sum] at a
    have b : 15 * ∑ n ∈ range (2*d), ∑ ω, VV F (T m) m ω n ≤ 2 * d * N := by
      rw [mul_sum]
      refine (sum_le_sum fun n hn => sum_VV hd hF.mono (hT m hm).1 (hF.diag m hmQ) m1 n (mem_range.1 hn)).trans ?_
      rw [sum_const, card_range, smul_eq_mul, hN]
    omega
  have tot : ∑ m ∈ Q, 15 * (N * d) ≤ ∑ m ∈ Q, (15 * ∑ ω, (JJ F m ω).card + 2 * d * N + 15 * ((2*d+1) * ∑ ω, SS F (T m) m ω)) := sum_le_sum one
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum] at tot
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
        refine (sum_le_sum fun z hz => sum_diffQ hF hj.1 (by rw [mem_range] at hz; omega)).trans ?_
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
  have err2 : ∑ m ∈ Q, ∑ ω, SS F (T m) m ω ≤ ∑ m ∈ MM d, ∑ ω, SS F (T m) m ω := sum_le_sum_of_subset hQ
  refine arithQ hd rfl hL hdL hq ?_ err
  have := Nat.mul_le_mul_left (15 * (2*d+1)) err2
  have e1 : Q.card * (15 * (N * d)) = 15 * (Q.card * N * d) := by ring
  rw [e1] at tot
  nlinarith
end CyclicFeedback
