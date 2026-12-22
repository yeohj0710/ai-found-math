import Grammar.Chain
import Grammar.Prob

/-! # Lemma 3.4: orders for which long groups are rare -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

/-- neighbouring blocks of `P_j` inside a block of `I_j` have the same label -/
theorem run_labels {q : ℕ} (hq : q % 2 = 0) {x : ℤ} {l : ℕ} (hb : Blk (H D (q + 1)) (q + 1) x l)
    (i : ℕ) (hi : pt D q x i < x + l) : lb D q x i = lb D q x 0 := by
  have hx : Cut D q x := Cut.of_succ hb.2.1
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := pt_lt hx i
    have h2 : x < pt D q x (i + 1) := (pt_mono hx) (Nat.succ_pos i)
    rw [← ih (by omega)]
    have h3 : ¬ Cut D (q + 1) (pt D q x (i + 1)) := by
      have := hb.2.2.2 (pt D q x (i + 1) - x).toNat (by omega) (by omega)
      rwa [show x + ((pt D q x (i + 1) - x).toNat : ℤ) = pt D q x (i + 1) by omega] at this
    have h4 : Rem D (H D q) q (pt D q x (i + 1)) := by
      by_contra h; exact h3 (cut_succ.2 ⟨pt_cut hx _, h⟩)
    rw [Rem, if_pos hq] at h4
    obtain ⟨l1, l2, a1, a2, a3⟩ := h4
    have b1 := pt_blk hx i
    have b2 := pt_blk hx (i + 1)
    have e2 := a2.1.unique b2
    have e1 : l1 = len D q (pt D q x i) := by
      refine a1.1.unique_left (l' := len D q (pt D q x i)) ?_
      have : pt D q x (i + 1) - (len D q (pt D q x i) : ℤ) = pt D q x i := by simp [pt]
      rwa [this]
    have e3 : pt D q x (i + 1) - (l1 : ℤ) = pt D q x i := by rw [e1]; simp [pt]
    unfold lb
    rw [← e2, ← a3, e3, e1]

theorem Agree.low {q : ℕ} {a b d : ℤ} (g : Agree D (H D (q + 1)) a b d) : Agree D (H D q) a b d :=
  ⟨g.1, fun x h1 h2 => by rw [H_low (Nat.le_succ q), g.2 x h1 h2, ← H_low (Nat.le_succ q)]⟩

/-- neighbouring active blocks of `I_j` have different labels -/
theorem adj_ne {q : ℕ} (hq : q % 2 = 0) {c : ℤ} {l l' : ℕ} (h1 : Act D (H D (q + 1)) (q + 1) (c - l) l)
    (h2 : Act D (H D (q + 1)) (q + 1) c l') :
    lab D (H D (q + 1)) (c - l) l ≠ lab D (H D (q + 1)) c l' := by
  intro e
  have hl : l = l' := by simpa [lab] using congrArg List.length e
  subst hl
  obtain ⟨b1, u1, n1, m1⟩ := h1
  obtain ⟨b2, u2, n2, m2⟩ := h2
  rw [show (q + 1) / 2 = q / 2 by omega] at u1 u2
  have g := (lab_agree e (by rw [b1.2.2.1, b2.2.2.1])).low
  have cx : Cut D q (c - l) := Cut.of_succ b1.2.1
  have cc : Cut D q c := Cut.of_succ b2.2.1
  have ec : c - (l:ℤ) + l = c := by ring
  have W : Win D q ((cuts D q (c - l) (c - l + l)).card + 1) (c - l) l :=
    ⟨n1, by omega, b1.1, cx, by rw [ec]; exact cc, rfl⟩
  set k := (cuts D q (c - l) (c - l + l)).card
  have hend := W.end_
  rw [ec] at hend
  have hlast : pt D q (c - l) k < c - l + l := by
    rw [ec]; exact (pt_lt cx k).trans_eq hend
  have L1 := run_labels hq b1 k hlast
  have hlen : pt D q (c - l) k + len D q (pt D q (c - l) k) = c := hend
  have B1 := pt_blk cx k
  have m1' : c - (l:ℤ) ≤ pt D q (c - l) k := (pt_mono cx).monotone (Nat.zero_le k)
  have B0 := pt_blk cx 0
  have h0le : pt D q (c - l) 0 + len D q (pt D q (c - l) 0) ≤ c := by
    have : pt D q (c - l) (0 + 1) ≤ pt D q (c - l) (k + 1) := (pt_mono cx).monotone (by omega)
    rw [hend] at this; exact this
  simp only [pt] at B0 h0le
  have B0' := g.blk le_rfl (by omega) B0
  rw [show c - (l:ℤ) + (c - (c - l)) = c by ring] at B0'
  have elen := B0'.unique (len_spec cc)
  have L0 := g.lab (x := c - l) (l := len D q (c - l)) le_rfl (by omega)
  rw [show c - (l:ℤ) + (c - (c - l)) = c by ring] at L0
  have hr : Rem D (H D q) q c := by
    rw [Rem, if_pos hq]
    have ex : c - ((len D q (pt D q (c - l) k) : ℕ) : ℤ) = pt D q (c - l) k := by omega
    refine ⟨len D q (pt D q (c - l) k), len D q c, ⟨by rw [ex]; exact B1, ?_, by omega, by omega⟩,
      ⟨len_spec cc, by omega, by omega, by omega⟩, ?_⟩
    · omega
    · rw [ex, ← elen, ← L0]
      exact L1
  exact (cut_succ.1 b2.2.1).2 hr

/-- the words of the groups of `k` blocks -/
def Grp (D : Data α) (q k : ℕ) : Set (List (α × ℕ)) :=
  {w | ∃ x l, Blk (H D (q + 1)) (q + 1) x l ∧ Win D q k x l ∧ lab D (H D q) x l = w}

/-- the blocks of a group are active and have no interior strict local minimum -/
theorem group_shape {q k : ℕ} (hq : q % 2 = 1) {x : ℤ} {l : ℕ}
    (hb : Blk (H D (q + 1)) (q + 1) x l) (hw : Win D q k x l) :
    (∀ i, i + 1 < k → Act D (H D q) q (pt D q x i) (len D q (pt D q x i)) ∧
      Act D (H D q) q (pt D q x (i + 1)) (len D q (pt D q x (i + 1)))) ∧
    (∀ i, i + 2 < k → ¬ (D.ρ (q / 2) (lb D q x (i + 1)) < D.ρ (q / 2) (lb D q x i) ∧
      D.ρ (q / 2) (lb D q x (i + 1)) < D.ρ (q / 2) (lb D q x (i + 2)))) := by
  have hx := hw.2.2.2.1
  have key : ∀ i, i + 1 < k → Act D (H D q) q (pt D q x i) (len D q (pt D q x i)) ∧
      Act D (H D q) q (pt D q x (i + 1)) (len D q (pt D q x (i + 1))) ∧
      ¬ ∃ l'' : ℕ, Act D (H D q) q (pt D q x (i + 2)) l'' ∧
        D.ρ (q / 2) (lb D q x (i + 1)) < D.ρ (q / 2) (lb D q x i) ∧
        D.ρ (q / 2) (lb D q x (i + 1)) < D.ρ (q / 2) (lab D (H D q) (pt D q x (i + 2)) l'') := by
    intro i hi
    have hm := (mem_cuts.1 (hw.pt_mem (show 0 < i + 1 by omega) hi)).1
    have h3 : ¬ Cut D (q + 1) (pt D q x (i + 1)) := by
      have := hb.2.2.2 (pt D q x (i + 1) - x).toNat (by omega) (by omega)
      rwa [show x + ((pt D q x (i + 1) - x).toNat : ℤ) = pt D q x (i + 1) by omega] at this
    have h4 : Rem D (H D q) q (pt D q x (i + 1)) := by
      by_contra h; exact h3 (cut_succ.2 ⟨pt_cut hx _, h⟩)
    rw [Rem, if_neg (by omega)] at h4
    obtain ⟨l1, l2, a1, a2, a3⟩ := h4
    have e2 := a2.1.unique (pt_blk hx (i + 1))
    have e1 : l1 = len D q (pt D q x i) := by
      refine a1.1.unique_left (l' := len D q (pt D q x i)) ?_
      have : pt D q x (i + 1) - (len D q (pt D q x i) : ℤ) = pt D q x i := by simp [pt]
      rw [this]; exact pt_blk hx i
    have e3 : pt D q x (i + 1) - (l1 : ℤ) = pt D q x i := by rw [e1]; simp [pt]
    rw [e3] at a1 a3
    subst e1 e2
    exact ⟨a1, a2, a3⟩
  refine ⟨fun i hi => ⟨(key i hi).1, (key i hi).2.1⟩, fun i hi h => ?_⟩
  exact (key i (by omega)).2.2 ⟨_, (key (i + 1) (by omega)).2.1, h.1, h.2⟩

/-- the same data with other orders -/
def Data.w (D : Data α) (ρ : ℕ → List (α × ℕ) → ℕ) : Data α := { D with ρ := ρ }

theorem H_congr {ρ : ℕ → List (α × ℕ) → ℕ} {j : ℕ} (h : ∀ i, i < j → ρ i = D.ρ i) :
    ∀ q, q ≤ 2 * j + 1 → H (D.w ρ) q = H D q := by
  intro q
  induction q with
  | zero => intro _; rfl
  | succ q ih =>
    intro hq
    have ih := ih (by omega)
    funext p
    rw [H_succ, H_succ, ih]
    have : Rem (D.w ρ) (H D q) q p ↔ Rem D (H D q) q p := by
      unfold Rem
      split_ifs with hq'
      · exact Iff.rfl
      · unfold RemGrp
        have e : (D.w ρ).ρ (q / 2) = D.ρ (q / 2) := h _ (by omega)
        rw [e]; exact Iff.rfl
    simp only [this]

theorem wset_congr {ρ : ℕ → List (α × ℕ) → ℕ} {j : ℕ} (h : ∀ i, i < j → ρ i = D.ρ i) {q : ℕ}
    (hq : q ≤ 2 * j + 1) (k : ℕ) : Wset (D.w ρ) q k = Wset D q k := by
  have e := H_congr h q hq
  have c : ∀ p, Cut (D.w ρ) q p ↔ Cut D q p := fun p => by unfold Cut; rw [e]
  have c' : ∀ a b, cuts (D.w ρ) q a b = cuts D q a b := fun a b => by
    ext p; rw [mem_cuts, mem_cuts, c]
  ext w
  unfold Wset Win
  simp only [Set.mem_setOf_eq, c, c', e]
  exact Iff.rfl

theorem lb_mem {q k : ℕ} {p : ℤ} {L : ℕ} (h : Win D q k p L) {i : ℕ} (hi : i < k) :
    lb D q p i ∈ Wset D q 1 := by
  have hx := h.2.2.2.1
  have b := pt_blk hx i
  have m1 : p ≤ pt D q p i := (pt_mono hx).monotone (Nat.zero_le i)
  have m2 : pt D q p (i + 1) ≤ p + L := by rw [← h.end_]; exact (pt_mono hx).monotone hi
  have := h.1
  have := h.2.1
  simp only [pt] at m2
  refine ⟨_, _, ⟨by omega, by omega, b.1, pt_cut hx i, b.2.2.1, ?_⟩, rfl⟩
  rw [Nat.add_eq_right, card_eq_zero]
  refine eq_empty_of_forall_notMem fun x hx' => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cuts.1 hx'
  have := b.2.2.2 (x - pt D q p i).toNat (by omega) (by omega)
  rw [show pt D q p i + ((x - pt D q p i).toNat : ℤ) = x by omega] at this
  exact this h3

/-- one step: an order that is at least as good as the average for the weights `c` -/
theorem one_step (hD : Scaled D) (j : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (N : ℕ) :
    ∃ f : List (α × ℕ) → ℕ,
      ∑ k ∈ Icc 2 N, c k * ((Grp (D.w (Function.update D.ρ j f)) (2 * j + 1) k).ncard : ℝ) ≤
        ∑ k ∈ Icc 2 N, c k * (2 / (((k + 1) / 2).factorial : ℝ) * (Wset D (2 * j + 1) k).ncard) := by
  set q := 2 * j + 1 with hq
  have hq2 : q / 2 = j := by omega
  have finW : ∀ k, (Wset D q k).Finite := fun k => (windows_len hD q k).1
  let Λ := {w // w ∈ Wset D q 1}
  haveI : Fintype Λ := (finW 1).fintype
  let ι : Λ → ℕ := fun w => (Fintype.equivFin Λ w).val
  have hι : Function.Injective ι := fun a b h => (Fintype.equivFin Λ).injective (Fin.ext h)
  let f : Equiv.Perm Λ → List (α × ℕ) → ℕ := fun σ w => if h : w ∈ Wset D q 1 then ι (σ ⟨w, h⟩) else 0
  let D' : Equiv.Perm Λ → Data α := fun σ => D.w (Function.update D.ρ j (f σ))
  have hρ : ∀ σ, ∀ i, i < j → Function.update D.ρ j (f σ) i = D.ρ i := fun σ i hi =>
    Function.update_of_ne hi.ne _ _
  have hH : ∀ σ, H (D' σ) q = H D q := fun σ => H_congr (hρ σ) q le_rfl
  have hC : ∀ σ p, Cut (D' σ) q p ↔ Cut D q p := fun σ p => by unfold Cut; rw [hH]
  have hW : ∀ σ k, Wset (D' σ) q k = Wset D q k := fun σ k => wset_congr (hρ σ) le_rfl k
  have hWin : ∀ σ k p L, Win (D' σ) q k p L ↔ Win D q k p L := by
    intro σ k p L
    have : cuts (D' σ) q p (p + L) = cuts D q p (p + L) := by
      ext x; rw [mem_cuts, mem_cuts, hC]
    unfold Win; rw [this, hC, hC]; exact Iff.rfl
  have hlen : ∀ σ p, Cut D q p → len (D' σ) q p = len D q p := by
    intro σ p hp
    have h1 := len_spec ((hC σ p).2 hp)
    rw [hH] at h1
    exact h1.unique (len_spec hp)
  have hpt : ∀ σ p, Cut D q p → ∀ i, pt (D' σ) q p i = pt D q p i := by
    intro σ p hp i
    induction i with
    | zero => rfl
    | succ i ih => simp only [pt]; rw [ih, hlen σ _ (pt_cut hp i)]
  have hlb : ∀ σ p, Cut D q p → ∀ i, lb (D' σ) q p i = lb D q p i := by
    intro σ p hp i
    unfold lb
    rw [hpt σ p hp, hlen σ _ (pt_cut hp i), hH]; rfl
  -- one word
  have word : ∀ k, 2 ≤ k → ∀ w ∈ Wset D q k,
      ((k + 1) / 2).factorial * (univ.filter fun σ => w ∈ Grp (D' σ) q k).card ≤
        2 * Fintype.card (Equiv.Perm Λ) := by
    rintro k hk w ⟨p, L, hw, e⟩
    set m := (k + 1) / 2 with hm
    have hcp := hw.2.2.2.1
    let a : Fin m → Λ := fun i => ⟨lb D q p i, lb_mem hw (by omega)⟩
    let b : Fin m → Λ := fun i => ⟨lb D q p (k - m + i), lb_mem hw (by omega)⟩
    have sub : (univ.filter fun σ => w ∈ Grp (D' σ) q k) ⊆
        (univ.filter fun σ : Equiv.Perm Λ => StrictMono fun i => ι (σ (a i))) ∪
        (univ.filter fun σ : Equiv.Perm Λ => StrictAnti fun i => ι (σ (b i))) := by
      intro σ hσ
      obtain ⟨x, l, hb, hwx, ex⟩ := (mem_filter.1 hσ).2
      have hwx' := (hWin σ k x l).1 hwx
      rw [hH] at ex
      have hcx := hwx'.2.2.2.1
      have same := hwx'.same hw (ex.trans e.symm)
      obtain ⟨s1, s2⟩ := group_shape (D := D' σ) (by omega) hb hwx
      have val : ∀ i, (hi : i < k) → (D' σ).ρ (q / 2) (lb (D' σ) q x i) =
          ι (σ ⟨lb D q p i, lb_mem hw hi⟩) := by
        intro i hi
        rw [hlb σ x hcx, same i hi, hq2]
        show Function.update D.ρ j (f σ) j _ = _
        rw [Function.update_self]
        exact dif_pos (lb_mem hw hi)
      have hne : ∀ i, i + 1 < k → (D' σ).ρ (q / 2) (lb (D' σ) q x i) ≠
          (D' σ).ρ (q / 2) (lb (D' σ) q x (i + 1)) := by
        intro i hi h
        rw [val i (by omega), val (i + 1) hi] at h
        have h1 := congrArg Subtype.val (σ.injective (hι h))
        simp only at h1
        rw [← same i (by omega), ← same (i + 1) hi, ← hlb σ x hcx, ← hlb σ x hcx] at h1
        obtain ⟨A1, A2⟩ := s1 i hi
        have e3 : pt (D' σ) q x (i + 1) - ((len (D' σ) q (pt (D' σ) q x i) : ℕ) : ℤ) =
            pt (D' σ) q x i := by simp [pt]
        refine adj_ne (D := D' σ) (q := 2 * j) (by omega) (c := pt (D' σ) q x (i + 1))
          (l := len (D' σ) q (pt (D' σ) q x i)) (l' := len (D' σ) q (pt (D' σ) q x (i + 1))) ?_ A2 ?_
        · rw [e3]; exact A1
        · rw [e3]; exact h1
      rcases unimodal (fun i => (D' σ).ρ (q / 2) (lb (D' σ) q x i)) k m (by omega) hne s2 with h | h
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        have : ∀ d i : ℕ, i + d + 1 < m → (D' σ).ρ (q / 2) (lb (D' σ) q x i) <
            (D' σ).ρ (q / 2) (lb (D' σ) q x (i + d + 1)) := by
          intro d
          induction d with
          | zero => intro i hi; exact h i hi
          | succ d ih => intro i hi; exact (ih i (by omega)).trans (h (i + d + 1) (by omega))
        intro i i' hii
        have hii' : i.val < i'.val := hii
        have := this (i' - i - 1) i (by omega)
        rw [show i.val + (i'.val - i.val - 1) + 1 = i'.val by omega, val _ (by omega),
          val _ (by omega)] at this
        exact this
      · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        have : ∀ d i : ℕ, k ≤ i + m → i + d + 1 < k → (D' σ).ρ (q / 2) (lb (D' σ) q x (i + d + 1)) <
            (D' σ).ρ (q / 2) (lb (D' σ) q x i) := by
          intro d
          induction d with
          | zero => intro i hi hi'; exact h i hi hi'
          | succ d ih =>
            intro i hi hi'; exact (h (i + d + 1) (by omega) (by omega)).trans (ih i hi (by omega))
        intro i i' hii
        have hii' : i.val < i'.val := hii
        have := this (i' - i - 1) (k - m + i) (by omega) (by omega)
        rw [show k - m + i.val + (i'.val - i.val - 1) + 1 = k - m + i'.val by omega,
          val _ (by omega), val _ (by omega)] at this
        exact this
    calc m.factorial * (univ.filter fun σ => w ∈ Grp (D' σ) q k).card
        ≤ m.factorial * (_ + _) := Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _))
      _ ≤ 2 * Fintype.card (Equiv.Perm Λ) := by
        have h1 := mono_prob ι hι m a
        have h2 := anti_prob ι hι m b
        rw [Nat.mul_add]
        convert Nat.add_le_add h1 h2 using 1
        ring
  -- the average
  have avg : ∑ σ : Equiv.Perm Λ, ∑ k ∈ Icc 2 N, c k * ((Grp (D' σ) q k).ncard : ℝ) ≤
      ∑ _σ : Equiv.Perm Λ, ∑ k ∈ Icc 2 N,
        c k * (2 / (((k + 1) / 2).factorial : ℝ) * (Wset D q k).ncard) := by
    rw [sum_comm, sum_const, card_univ, nsmul_eq_mul, mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [← mul_sum]
    have hk2 := (mem_Icc.1 hk).1
    have h1 : ∀ σ, (Grp (D' σ) q k).ncard =
        ((finW k).toFinset.filter fun w => w ∈ Grp (D' σ) q k).card := by
      intro σ
      rw [← Set.ncard_coe_finset]
      congr 1
      ext w
      simp only [coe_filter, Set.mem_setOf_eq, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨x, l, h1, h2, h3⟩
        exact ⟨(hW σ k) ▸ ⟨x, l, h2, h3⟩, x, l, h1, h2, h3⟩
      · exact fun h => h.2
    have h2 : (((k + 1) / 2).factorial : ℝ) * ∑ σ, ((Grp (D' σ) q k).ncard : ℝ) ≤
        (Wset D q k).ncard * (2 * Fintype.card (Equiv.Perm Λ)) := by
      have : ((k + 1) / 2).factorial * ∑ σ, (Grp (D' σ) q k).ncard ≤
          (Wset D q k).ncard * (2 * Fintype.card (Equiv.Perm Λ)) := by
        rw [sum_congr rfl fun σ _ => h1 σ]
        simp only [card_filter]
        rw [sum_comm, mul_sum]
        have e : (Wset D q k).ncard = (finW k).toFinset.card := Set.ncard_eq_toFinset_card _ (finW k)
        rw [e, ← smul_eq_mul (finW k).toFinset.card]
        refine sum_le_card_nsmul _ _ _ fun w hw => ?_
        have := word k hk2 w ((finW k).mem_toFinset.1 hw)
        rwa [card_filter] at this
      exact_mod_cast this
    have h3 : (0:ℝ) < ((k + 1) / 2).factorial := by exact_mod_cast Nat.factorial_pos _
    have h4 : ∑ σ, ((Grp (D' σ) q k).ncard : ℝ) ≤
        (Wset D q k).ncard * (2 * Fintype.card (Equiv.Perm Λ)) / ((k + 1) / 2).factorial := by
      rw [le_div_iff₀ h3, mul_comm]; exact h2
    calc c k * ∑ σ, ((Grp (D' σ) q k).ncard : ℝ) ≤ c k * _ := mul_le_mul_of_nonneg_left h4 (hc k)
      _ = _ := by field_simp
  obtain ⟨σ, -, hσ⟩ := exists_le_of_sum_le (univ_nonempty (α := Equiv.Perm Λ)) avg
  exact ⟨f σ, hσ⟩

end Grammar.Parts
