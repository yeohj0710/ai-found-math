import Grammar.Colour
import Grammar.Write

/-! # Greedy colours make long groups rare -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

/-- the labels of `k` blocks from `p` on -/
noncomputable def lseq (D : Data α) (q : ℕ) (p : ℤ) (k : ℕ) : List (List (α × ℕ)) := (List.range k).map (lb D q p)

@[simp] theorem lseq_length (q : ℕ) (p : ℤ) (k : ℕ) : (lseq D q p k).length = k := by simp [lseq]

def LS (D : Data α) (q k : ℕ) : Set (List (List (α × ℕ))) := {a | ∃ p L, Win D q k p L ∧ lseq D q p k = a}

theorem lab_add (h : ℤ → ℕ) (x : ℤ) (l l' : ℕ) : lab D h x (l + l') = lab D h x l ++ lab D h (x + l) l' := by
  unfold lab
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.cast_add, add_assoc]

theorem lseq_flatten {q : ℕ} {p : ℤ} (h : Cut D q p) (k : ℕ) :
    (lseq D q p k).flatten = lab D (H D q) p (pt D q p k - p).toNat := by
  induction k with
  | zero => simp [lseq, pt, lab]
  | succ k ih =>
    unfold lseq at ih ⊢
    rw [List.range_succ, List.map_append, List.flatten_append, ih]
    have h1 : p ≤ pt D q p k := (pt_mono h).monotone (Nat.zero_le k)
    have e : (pt D q p (k + 1) - p).toNat = (pt D q p k - p).toNat + len D q (pt D q p k) := by
      simp only [pt]; omega
    rw [e, lab_add, show p + ((pt D q p k - p).toNat : ℤ) = pt D q p k by omega]
    simp [lb]

theorem ls_card (hD : Scaled D) (q k : ℕ) : (LS D q k).Finite ∧ (LS D q k).ncard ≤ (Wset D q k).ncard := by
  have hf := (windows_len hD q k).1
  have hsub : ∀ a ∈ LS D q k, a.flatten ∈ Wset D q k := by
    rintro a ⟨p, L, h, rfl⟩
    refine ⟨p, L, h, ?_⟩
    rw [lseq_flatten h.2.2.2.1, h.end_]; congr 1; omega
  have hinj : Set.InjOn List.flatten (LS D q k) := by
    rintro a ⟨p, L, h, rfl⟩ a' ⟨p', L', h', rfl⟩ e
    simp only [lseq_flatten h.2.2.2.1, h.end_, lseq_flatten h'.2.2.2.1, h'.end_] at e
    rw [show (p + (L:ℤ) - p).toNat = L by omega, show (p' + (L':ℤ) - p').toNat = L' by omega] at e
    exact List.map_congr_left fun i hi => h.same h' e i (List.mem_range.1 hi)
  exact ⟨Set.Finite.of_finite_image (hf.subset (Set.image_subset_iff.2 hsub)) hinj,
    Set.ncard_le_ncard_of_injOn _ hsub hinj hf⟩

/-- the first blocks of a window -/
theorem Win.init {q k k' : ℕ} {x : ℤ} {l : ℕ} (h : Win D q k x l) (h1 : 1 ≤ k') (h2 : k' ≤ k) :
    Win D q k' x (pt D q x k' - x).toNat := by
  have hx := h.2.2.2.1
  have m1 : x < pt D q x k' := (pt_mono hx) h1
  have m2 : pt D q x k' ≤ x + l := by rw [← h.end_]; exact (pt_mono hx).monotone h2
  have e : x + ((pt D q x k' - x).toNat : ℤ) = pt D q x k' := by omega
  have := h.1
  have := h.2.1
  refine ⟨h.1, by omega, by omega, hx, by rw [e]; exact pt_cut hx k', ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, k' = i + 1 := ⟨k' - 1, by omega⟩
  rw [e, pt_count hx i]

/-- the first blocks of a group form a bad sequence -/
theorem group_bad {j k k' : ℕ} (hinj : ∀ a ∈ Wset D (2 * j + 1) 1, ∀ b ∈ Wset D (2 * j + 1) 1, D.ρ j a = D.ρ j b → a = b)
    {x : ℤ} {l : ℕ} (hb : Blk (H D (2 * j + 2)) (2 * j + 2) x l) (hw : Win D (2 * j + 1) k x l) (h1 : 2 ≤ k')
    (h2 : k' ≤ k) : Bad (D.ρ j) (lseq D (2 * j + 1) x k') := by
  obtain ⟨s1, s2⟩ := group_shape (q := 2 * j + 1) (by omega) hb hw
  rw [show (2 * j + 1) / 2 = j by omega] at s2
  have hne : ∀ i, i + 1 < k → D.ρ j (lb D (2 * j + 1) x i) ≠ D.ρ j (lb D (2 * j + 1) x (i + 1)) := by
    intro i hi h
    have h3 := hinj _ (lb_mem hw (by omega)) _ (lb_mem hw hi) h
    obtain ⟨A1, A2⟩ := s1 i hi
    have e3 : pt D (2 * j + 1) x (i + 1) - ((len D (2 * j + 1) (pt D (2 * j + 1) x i) : ℕ) : ℤ) =
        pt D (2 * j + 1) x i := by simp [pt]
    refine adj_ne (q := 2 * j) (by omega) (c := pt D (2 * j + 1) x (i + 1))
      (l := len D (2 * j + 1) (pt D (2 * j + 1) x i)) (l' := len D (2 * j + 1) (pt D (2 * j + 1) x (i + 1))) ?_ A2 ?_
    · rw [e3]; exact A1
    · rw [e3]; exact h3
  have el : (lseq D (2 * j + 1) x k').length = k' := lseq_length _ _ _
  have trans : ∀ (F : ℕ → ℕ) (a b : ℕ), (∀ i, a ≤ i → i + 1 < b → F i < F (i + 1)) →
      ∀ i i', a ≤ i → i < i' → i' < b → F i < F i' := by
    intro F a b h i i' h1 h2 h3
    obtain ⟨d, rfl⟩ : ∃ d, i' = i + d + 1 := ⟨i' - i - 1, by omega⟩
    clear h2
    induction d with
    | zero => exact h i h1 h3
    | succ d ih => exact (ih (by omega)).trans (h (i + d + 1) (by omega) (by omega))
  rcases unimodal (fun i => D.ρ j (lb D (2 * j + 1) x i)) k' (hf k') (by unfold hf; omega)
    (fun i hi => hne i (by omega)) (fun i hi => s2 i (by omega)) with h | h
  · left
    rw [el, List.pairwise_iff_getElem]
    intro i i' h3 h4 h5
    simp only [List.length_take, el] at h3 h4
    simp only [List.getElem_take, lseq, List.getElem_map, List.getElem_range]
    exact trans (fun i => D.ρ j (lb D (2 * j + 1) x i)) 0 (hf k') (fun i _ h6 => h i h6) i i' (Nat.zero_le _) h5 (by omega)
  · right
    rw [el, List.pairwise_iff_getElem]
    intro i i' h3 h4 h5
    simp only [List.length_drop, el] at h3 h4
    simp only [List.getElem_drop, lseq, List.getElem_map, List.getElem_range]
    -- decreasing: pass to a bounded reflection
    have dec : ∀ d i, k' ≤ i + hf k' → i + d + 1 < k' →
        D.ρ j (lb D (2 * j + 1) x (i + d + 1)) < D.ρ j (lb D (2 * j + 1) x i) := by
      intro d
      induction d with
      | zero => intro i h6 h7; exact h i h6 h7
      | succ d ih => intro i h6 h7; exact (h (i + d + 1) (by omega) (by omega)).trans (ih i h6 (by omega))
    have hh := hf_le k' (by omega)
    have := dec (i' - i - 1) (k' - hf k' + i) (by omega) (by omega)
    rwa [show k' - hf k' + i + (i' - i - 1) + 1 = k' - hf k' + i' by omega] at this

/-! ## The series -/

/-- twice the number of patterns times their probability -/
noncomputable def pr (k : ℕ) : ℝ := 2 * (hf k + 1) / 2 ^ hf k

theorem series : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ k ∈ Icc 2 N, (k:ℝ) ^ 3 * pr k * (k + 1) ≤ C := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 5 (show ‖(3/4:ℝ)‖ < 1 by norm_num)
  refine ⟨16 * (∑' n : ℕ, (n:ℝ) ^ 5 * (3/4) ^ n) + 1, by positivity, fun N => ?_⟩
  have h1 : ∀ k ∈ Icc 2 N, (k:ℝ) ^ 3 * pr k * (k + 1) ≤ 16 * ((k:ℝ) ^ 5 * (3/4) ^ k) := by
    intro k hk
    have hk2 := (mem_Icc.1 hk).1
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk2
    have a1 : (hf k : ℝ) ≤ k := by exact_mod_cast hf_le k (by omega)
    have a2 : (1:ℝ) / 2 ^ hf k ≤ (3/4) ^ k := by
      have h2 : k ≤ 2 * hf k := by unfold hf; omega
      calc (1:ℝ) / 2 ^ hf k = (1/2) ^ hf k := by rw [one_div_pow]
        _ ≤ ((3/4) ^ 2) ^ hf k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (3/4) ^ (2 * hf k) := by rw [pow_mul]
        _ ≤ (3/4) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    have a3 : pr k ≤ 2 * (k + 1) * (3/4) ^ k := by
      unfold pr
      calc _ = 2 * ((hf k : ℝ) + 1) * (1 / 2 ^ hf k) := by ring
        _ ≤ _ := by gcongr
    calc (k:ℝ) ^ 3 * pr k * (k + 1) ≤ (k:ℝ) ^ 3 * (2 * (k + 1) * (3/4) ^ k) * (k + 1) := by gcongr
      _ = 2 * ((k:ℝ) + 1) ^ 2 * k ^ 3 * (3/4) ^ k := by ring
      _ ≤ 2 * (2 * (k:ℝ)) ^ 2 * k ^ 3 * (3/4) ^ k := by gcongr; linarith
      _ ≤ _ := by
        have : 0 ≤ (k:ℝ) ^ 5 * (3/4) ^ k := by positivity
        nlinarith
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have := hs.sum_le_tsum (Icc 2 N) fun k _ => by positivity
  linarith

/-! ## One step -/

/-- the weights: `k^3`, and `Z` for sequences of maximal length `w` -/
def wt (w Z k : ℕ) : ℕ := if k < w then k ^ 3 else Z

/-- the order at step `j` comes from greedy colours, with sequences of at most `2M` labels -/
structure ColOrd (D : Data α) (j M Z : ℕ) (pw : List ℕ) (L : List (List (α × ℕ))) (seqs : List (List (List (α × ℕ)))) :
    Prop where
  nd : L.Nodup
  mem : ∀ a, a ∈ L ↔ a ∈ Wset D (2 * j + 1) 1
  nds : seqs.Nodup
  mems : ∀ a, a ∈ seqs ↔ ∃ k, 2 ≤ k ∧ k ≤ 2 * M ∧ a ∈ LS D (2 * j + 1) k
  hpw : ∀ r, r ≤ M → pw.getD r 0 = 2 ^ (M - r)
  hρ : D.ρ j = rk L (greedy pw (cls (wt (2 * M) Z) seqs) L)

theorem rk_inj {Λ : Type} [DecidableEq Λ] {L O : List Λ} {a b : Λ} (ha : a ∈ L) (hb : b ∈ L)
    (h : rk L O a = rk L O b) : a = b := by
  have h1 := List.idxOf_lt_length_iff.2 ha
  have h2 := List.idxOf_lt_length_iff.2 hb
  have h3 : L.idxOf a = L.idxOf b := by
    unfold rk at h; split_ifs at h <;> omega
  exact (List.idxOf_inj ha).1 h3

theorem colour_step (hD : Scaled D) {T : List α} (hT : Text D T) (h0 : T ≠ []) {j M Z : ℕ} {pw : List ℕ}
    {L : List (List (α × ℕ))} {seqs : List (List (List (α × ℕ)))} (h : ColOrd D j M Z pw L seqs)
    (hj : ((3:ℝ) / 2) ^ j ≤ 3 / 2 * D.n) {C : ℝ}
    (hC : ∀ N : ℕ, ∑ k ∈ Icc 2 N, (k:ℝ) ^ 3 * pr k * (k + 1) ≤ C) (hM : 1 ≤ M)
    (hZ1 : (600 * C + 1) * (3 * D.n) < Z) (hZ2 : (Z:ℝ) * pr (2 * M) * (600 * (2 * M + 1)) ≤ 1) :
    ∀ B : ℝ, 0 < B → ∑ k ∈ (Icc 2 D.n).filter (fun k : ℕ => B < k),
        (k * B) * ((Grp D (2 * j + 1) k).ncard : ℝ) ≤ (600 * C + 1) * Parts.M D.n (gamma T) j / B := by
  have e : (2 * j + 1) / 2 = j := by omega
  have hn : 0 < D.n := by rw [hT.1]; exact List.length_pos_iff.2 h0
  have hC0 : 0 ≤ C := by simpa using hC 0
  have hs : (0:ℝ) < ((3:ℝ) / 2) ^ j := by positivity
  set μ := Parts.M D.n (gamma T) j with hμ
  have hμ0 : 1 ≤ μ := by
    refine le_min ?_ ?_
    · exact (one_delta h0).trans (delta_le_gamma T)
    · rw [le_div_iff₀ hs]; linarith [(Nat.cast_nonneg D.n : (0:ℝ) ≤ D.n)]
  have hμn : μ ≤ 3 * D.n := (min_le_right _ _).trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
  have hinj : ∀ a ∈ Wset D (2 * j + 1) 1, ∀ b ∈ Wset D (2 * j + 1) 1, D.ρ j a = D.ρ j b → a = b := by
    intro a ha b hb hab
    rw [h.hρ] at hab
    exact rk_inj ((h.mem a).2 ha) ((h.mem b).2 hb) hab
  have hls : ∀ k, ((LS D (2 * j + 1) k).ncard : ℝ) ≤ 600 * ((k + 1) * μ) := by
    intro k
    have h1 := wset_M hD hT h0 (2 * j + 1) k (by rw [e]; exact hj)
    rw [e] at h1
    exact le_trans (by exact_mod_cast (ls_card hD (2 * j + 1) k).2) h1
  -- total weight of the bad sequences
  let bad := seqs.toFinset.filter fun a => Bad (D.ρ j) a
  have hlen : ∀ a k, a ∈ LS D (2 * j + 1) k → a.length = k := by
    rintro a k ⟨p, l, -, rfl⟩; simp
  have hW : ∑ a ∈ bad, (wt (2 * M) Z a.length : ℝ) ≤ (600 * C + 1) * μ := by
    have h1 := colour_le (Λ := List (α × ℕ)) h.hpw h.nd (wt := wt (2 * M) Z) (seqs := seqs) (by
      intro a ha
      obtain ⟨k, k1, k2, k3⟩ := (h.mems a).1 ha
      have k4 := hlen a k k3
      refine ⟨by omega, by rw [k4]; unfold hf; omega, fun x hx => ?_⟩
      obtain ⟨p, l, k5, rfl⟩ := k3
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (h.mem _).2 (lb_mem k5 (List.mem_range.1 hi)))
    rw [← h.hρ] at h1
    have h2 : ((seqs.filter fun a => Bad (D.ρ j) a).map fun a => wt (2 * M) Z a.length * 2 ^ M).sum =
        ∑ a ∈ bad, wt (2 * M) Z a.length * 2 ^ M := by
      rw [← List.sum_toFinset _ (h.nds.filter _)]
      refine sum_congr ?_ fun _ _ => rfl
      ext a; simp [bad]
    have h3 : (seqs.map fun a => wt (2 * M) Z a.length * (2 * ((hf a.length + 1) * 2 ^ (M - hf a.length)))).sum =
        ∑ a ∈ seqs.toFinset, wt (2 * M) Z a.length * (2 * ((hf a.length + 1) * 2 ^ (M - hf a.length))) :=
      (List.sum_toFinset _ h.nds).symm
    have h1' := h2.symm.le.trans (h1.trans h3.le)
    have h4 : (∑ a ∈ bad, (wt (2 * M) Z a.length : ℝ)) * 2 ^ M ≤
        (∑ a ∈ seqs.toFinset, (wt (2 * M) Z a.length : ℝ) * pr a.length) * 2 ^ M := by
      have h5 := (Nat.cast_le (α := ℝ)).2 h1'
      push_cast at h5
      rw [sum_mul, sum_mul]
      refine h5.trans (le_of_eq (sum_congr rfl fun a ha => ?_))
      obtain ⟨k, k1, k2, k3⟩ := (h.mems a).1 (List.mem_toFinset.1 ha)
      have k4 := hlen a k k3
      have k5 : hf a.length ≤ M := by rw [k4]; unfold hf; omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le k5
      unfold pr
      generalize wt (2 * M) Z a.length = u
      rw [show M - hf a.length = d by omega]
      conv_rhs => rw [hd, pow_add]
      field_simp
    refine (le_of_mul_le_mul_right h4 (by positivity)).trans ?_
    have h6 : ∑ a ∈ seqs.toFinset, (wt (2 * M) Z a.length : ℝ) * pr a.length =
        ∑ k ∈ Icc 2 (2 * M), (wt (2 * M) Z k : ℝ) * pr k * (LS D (2 * j + 1) k).ncard := by
      rw [← sum_fiberwise_of_maps_to (t := Icc 2 (2 * M)) (g := List.length) (fun a ha => by
        obtain ⟨k, k1, k2, k3⟩ := (h.mems a).1 (List.mem_toFinset.1 ha)
        rw [hlen a k k3]; exact mem_Icc.2 ⟨k1, k2⟩)]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨k1, k2⟩ := mem_Icc.1 hk
      rw [sum_congr rfl (g := fun _ => (wt (2 * M) Z k : ℝ) * pr k) fun a ha => by rw [(mem_filter.1 ha).2],
        sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      rw [← Set.ncard_coe_finset]
      congr 1
      ext a
      simp only [coe_filter, List.mem_toFinset, Set.mem_setOf_eq]
      constructor
      · rintro ⟨b1, b2⟩
        obtain ⟨k', -, -, b3⟩ := (h.mems a).1 b1
        rwa [← b2, hlen a k' b3]
      · exact fun b => ⟨(h.mems a).2 ⟨k, k1, k2, b⟩, hlen a k b⟩
    rw [h6]
    have hpr : ∀ k, 0 ≤ pr k := fun k => by unfold pr; positivity
    have h7 : Icc 2 (2 * M) = insert (2 * M) (Icc 2 (2 * M - 1)) := by
      ext k; simp only [mem_insert, mem_Icc]; omega
    rw [h7, sum_insert (by simp; omega)]
    have h8 : (wt (2 * M) Z (2 * M) : ℝ) * pr (2 * M) * (LS D (2 * j + 1) (2 * M)).ncard ≤ μ := by
      rw [show wt (2 * M) Z (2 * M) = Z by simp [wt]]
      calc _ ≤ (Z:ℝ) * pr (2 * M) * (600 * (((2 * M : ℕ) + 1) * μ)) :=
            mul_le_mul_of_nonneg_left (hls _) (mul_nonneg (Nat.cast_nonneg _) (hpr _))
        _ = ((Z:ℝ) * pr (2 * M) * (600 * (2 * M + 1))) * μ := by push_cast; ring
        _ ≤ 1 * μ := mul_le_mul_of_nonneg_right hZ2 (by linarith)
        _ = μ := one_mul _
    have h9 : ∑ k ∈ Icc 2 (2 * M - 1), (wt (2 * M) Z k : ℝ) * pr k * (LS D (2 * j + 1) k).ncard ≤ 600 * C * μ := by
      calc _ ≤ ∑ k ∈ Icc 2 (2 * M - 1), (k:ℝ) ^ 3 * pr k * (k + 1) * (600 * μ) := by
            refine sum_le_sum fun k hk => ?_
            have hk := mem_Icc.1 hk
            rw [show wt (2 * M) Z k = k ^ 3 by unfold wt; rw [if_pos (by omega)]]
            push_cast
            calc _ ≤ (k:ℝ) ^ 3 * pr k * (600 * ((k + 1) * μ)) :=
                  mul_le_mul_of_nonneg_left (hls k) (mul_nonneg (by positivity) (hpr k))
              _ = _ := by ring
        _ ≤ C * (600 * μ) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
        _ = _ := by ring
    linarith
  -- no group has `2M` blocks
  have hshort : ∀ k, 2 ≤ k → (Grp D (2 * j + 1) k).Nonempty → k < 2 * M := by
    rintro k hk ⟨w, x, l, hb, hw, he⟩
    by_contra hcon
    have h1 := group_bad hinj hb hw (k' := 2 * M) (by omega) (by omega)
    have h2 : lseq D (2 * j + 1) x (2 * M) ∈ bad := mem_filter.2 ⟨List.mem_toFinset.2 ((h.mems _).2
      ⟨2 * M, by omega, le_rfl, x, _, hw.init (by omega) (by omega), rfl⟩), h1⟩
    have h3 := single_le_sum (f := fun a => (wt (2 * M) Z a.length : ℝ)) (fun _ _ => Nat.cast_nonneg _) h2
    simp only [lseq_length, wt, lt_irrefl, if_false] at h3
    have h4 : (600 * C + 1) * μ ≤ (600 * C + 1) * (3 * D.n) := mul_le_mul_of_nonneg_left hμn (by linarith)
    have h5 := h3.trans hW
    linarith
  -- groups are bad sequences
  have hG : ∑ k ∈ Icc 2 D.n, (k:ℝ) ^ 3 * ((Grp D (2 * j + 1) k).ncard : ℝ) ≤ (600 * C + 1) * μ := by
    refine le_trans ?_ hW
    have h1 : ∑ a ∈ bad, (wt (2 * M) Z a.length : ℝ) ≥
        ∑ k ∈ Icc 2 D.n, ∑ a ∈ bad.filter (fun a => a.length = k), (wt (2 * M) Z a.length : ℝ) := by
      rw [ge_iff_le, ← sum_biUnion]
      · exact sum_le_sum_of_subset_of_nonneg (fun a ha => by
          obtain ⟨k, -, h2⟩ := mem_biUnion.1 ha; exact (mem_filter.1 h2).1) fun _ _ _ => Nat.cast_nonneg _
      · intro k _ k' _ hkk
        refine disjoint_left.2 fun a h2 h3 => hkk ?_
        rw [← (mem_filter.1 h2).2, ← (mem_filter.1 h3).2]
    refine le_trans (sum_le_sum fun k hk => ?_) h1
    have hk2 := (mem_Icc.1 hk).1
    rcases (Grp D (2 * j + 1) k).eq_empty_or_nonempty with h2 | h2
    · rw [h2]; simp; exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h3 := hshort k hk2 h2
    rw [sum_congr rfl (g := fun _ => (k:ℝ) ^ 3) fun a ha => by
      rw [(mem_filter.1 ha).2]; unfold wt; rw [if_pos h3]; push_cast; rfl, sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
    -- the flattening is onto
    have h4 : Grp D (2 * j + 1) k ⊆ List.flatten '' ((bad.filter fun a => a.length = k : Finset _) : Set _) := by
      rintro w ⟨x, l, hb, hw, rfl⟩
      refine ⟨lseq D (2 * j + 1) x k, mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨List.mem_toFinset.2 ((h.mems _).2
        ⟨k, hk2, h3.le, x, l, hw, rfl⟩), group_bad hinj hb hw hk2 le_rfl⟩, by simp⟩), ?_⟩
      rw [lseq_flatten hw.2.2.2.1, hw.end_]; congr 1; omega
    refine (Set.ncard_le_ncard h4 ((finite_toSet _).image _)).trans ?_
    refine (Set.ncard_image_le (finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
  intro B hB
  rw [le_div_iff₀ hB, sum_mul]
  refine le_trans ?_ hG
  refine le_trans (sum_le_sum fun k hk => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun k _ _ => by positivity)
  have hk' : B < (k:ℝ) := (mem_filter.1 hk).2
  have h5 : (k:ℝ) * B * B ≤ (k:ℝ) ^ 3 := by
    have : B * B ≤ (k:ℝ) * k := mul_le_mul hk'.le hk'.le hB.le (by positivity)
    nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  calc _ = (k:ℝ) * B * B * ((Grp D (2 * j + 1) k).ncard : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)

end Grammar.Parts
