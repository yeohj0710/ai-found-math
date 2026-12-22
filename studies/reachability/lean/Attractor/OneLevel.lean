import Mathlib

/-!
# Lemma 4.4 (the cost of one level)

`X` are the leaves (labels of the first side of all groups), `grp` their group and `rk` their rank in
the list of the group. A charge `i` has a cell `cell i = (group, first block, rest)`, a node `A i`
(the set of leaves below it), a key `y i`, a size `lam i` and the two potentials `zu i`, `zD i`.
-/

open Finset

namespace Attractor

variable {X Γ I Y S : Type*} [Fintype X] [Fintype I] [Fintype Y]
  [DecidableEq X] [DecidableEq Γ] [DecidableEq Y] [DecidableEq S] [DecidableEq I]

/-- total weight below a node for a key -/
def below (wt : X → Y → ℝ) (a : Finset X) (y : Y) : ℝ := ∑ x ∈ a, wt x y

/-- the leaves of group `g` in the node `a` -/
def part (grp : X → Γ) (a : Finset X) (g : Γ) : Finset X := a.filter fun x => grp x = g

/-- number of cells that charges inside one node with one key can touch -/
theorem cells_in_node (grp : X → Γ) (rk : X → ℕ) (k : ℕ) (hk : 0 < k) (a : Finset X)
    (hint : ∀ g, ∃ lo, ∀ x ∈ part grp a g, lo ≤ rk x ∧ rk x < lo + (part grp a g).card)
    (rest : Γ → Finset S) (hrest : ∀ g, (rest g).card ≤ 3)
    (F : Finset (Γ × ℕ × S))
    (hF : ∀ c ∈ F, k ≤ (part grp a c.1).card ∧ c.2.2 ∈ rest c.1 ∧
      ∃ x ∈ part grp a c.1, c.2.1 ≤ rk x / k + 1 ∧ rk x / k ≤ c.2.1 + 1) :
    (F.card : ℝ) ≤ 15 * a.card / k := by
  classical
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let Gs : Finset Γ := F.image fun c => c.1
  -- cells of one group
  have one : ∀ g ∈ Gs, ((F.filter fun c => c.1 = g).card : ℝ) ≤ 15 * (part grp a g).card / k := by
    intro g hg
    obtain ⟨c₀, hc₀, rfl⟩ := mem_image.1 hg
    set s := (part grp a c₀.1).card with hs
    have hsk : k ≤ s := (hF c₀ hc₀).1
    obtain ⟨lo, hlo⟩ := hint c₀.1
    let B : Finset ℕ := Icc (lo / k - 1) ((lo + s - 1) / k + 1)
    have sub : (F.filter fun c => c.1 = c₀.1) ⊆
        ({c₀.1} : Finset Γ) ×ˢ (B ×ˢ rest c₀.1) := by
      intro c hc
      obtain ⟨hcF, hcg⟩ := mem_filter.1 hc
      obtain ⟨-, h2, x, hx, h3, h4⟩ := hF c hcF
      rw [hcg] at hx h2
      obtain ⟨l1, l2⟩ := hlo x hx
      have e1 : lo / k ≤ rk x / k := Nat.div_le_div_right l1
      have e2 : rk x / k ≤ (lo + s - 1) / k := Nat.div_le_div_right (by omega)
      simp only [mem_product, mem_singleton, B, mem_Icc]
      exact ⟨hcg, ⟨by omega, by omega⟩, h2⟩
    have card1 : (F.filter fun c => c.1 = c₀.1).card ≤ B.card * 3 := by
      refine (card_le_card sub).trans ?_
      rw [card_product, card_product, card_singleton, one_mul]
      exact Nat.mul_le_mul_left _ (hrest _)
    have divb : (lo + s - 1) / k ≤ lo / k + s / k + 1 := by
      have h1 : lo + s - 1 ≤ lo + s := Nat.sub_le _ _
      refine (Nat.div_le_div_right h1).trans ?_
      have h2 := Nat.div_add_mod lo k
      have h3 := Nat.div_add_mod s k
      have h4 := Nat.mod_lt lo hk
      have h5 := Nat.mod_lt s hk
      rw [Nat.div_le_iff_le_mul_add_pred hk]
      nlinarith [Nat.sub_add_cancel hk]
    have cardB : B.card ≤ s / k + 4 := by
      have cb : B.card = (lo + s - 1) / k + 1 + 1 - (lo / k - 1) := Nat.card_Icc _ _
      rw [cb]
      generalize (lo + s - 1) / k = X at divb ⊢
      generalize lo / k = Y at divb ⊢
      generalize s / k = Z at divb ⊢
      omega
    have hq : 1 ≤ s / k := (Nat.one_le_div_iff hk).2 hsk
    have card2 : (F.filter fun c => c.1 = c₀.1).card ≤ 15 * (s / k) := by omega
    calc ((F.filter fun c => c.1 = c₀.1).card : ℝ) ≤ ((15 * (s / k) : ℕ) : ℝ) := by exact_mod_cast card2
      _ = 15 * ((s / k : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 15 * ((s:ℝ) / k) := by gcongr; exact Nat.cast_div_le
      _ = 15 * s / k := by ring
  have split : F.card = ∑ g ∈ Gs, (F.filter fun c => c.1 = g).card :=
    card_eq_sum_card_image (fun c : Γ × ℕ × S => c.1) F
  have parts : ∑ g ∈ Gs, (part grp a g).card ≤ a.card := by
    have h := card_eq_sum_card_fiberwise (f := grp) (s := a.filter fun x => grp x ∈ Gs) (t := Gs)
      (fun x hx => by simpa using (mem_filter.1 hx).2)
    refine le_trans (le_of_eq ?_) (card_filter_le a fun x => grp x ∈ Gs)
    rw [h]
    refine sum_congr rfl fun g hg => ?_
    congr 1
    ext x
    simp only [part, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hg⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  calc (F.card : ℝ) = ∑ g ∈ Gs, ((F.filter fun c => c.1 = g).card : ℝ) := by
        rw [split]; push_cast; rfl
    _ ≤ ∑ g ∈ Gs, 15 * ((part grp a g).card : ℝ) / k := sum_le_sum one
    _ = 15 * (∑ g ∈ Gs, (part grp a g).card : ℕ) / k := by
        push_cast; rw [mul_sum, sum_div]
    _ ≤ 15 * a.card / k := by gcongr

theorem one_level
    (grp : X → Γ) (rk : X → ℕ) (k : ℕ) (hk : 0 < k)
    -- the nodes form a forest and list intervals of every group
    (nodes : Finset (Finset X))
    (lam_nodes : ∀ a ∈ nodes, ∀ b ∈ nodes, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b)
    (hint : ∀ a ∈ nodes, ∀ g, ∃ lo, ∀ x ∈ part grp a g,
      lo ≤ rk x ∧ rk x < lo + (part grp a g).card)
    -- the charges
    (cell : I → Γ × ℕ × S) (A : I → Finset X) (y : I → Y) (lam zu zD : I → ℝ)
    (hA : ∀ i, A i ∈ nodes) (hlam : ∀ i, 0 ≤ lam i) (hzu : ∀ i, 0 < zu i)
    (hcell : ∀ c, ∑ i ∈ univ.filter (fun i => cell i = c), lam i ≤ 1)
    -- (C1)
    (hbig : ∀ i, k ≤ (part grp (A i) (cell i).1).card)
    (hfirst : ∀ i, ∃ x ∈ part grp (A i) (cell i).1,
      (cell i).2.1 ≤ rk x / k + 1 ∧ rk x / k ≤ (cell i).2.1 + 1)
    (rest : Y → Γ → Finset S) (hrest : ∀ v g, (rest v g).card ≤ 3)
    (hkey : ∀ i, (cell i).2.2 ∈ rest (y i) (cell i).1)
    -- (C2), after applying the master inequality to each leaf
    (K : ℝ) (hC2 : ∀ x, ∑ i ∈ univ.filter (fun i => x ∈ A i), lam i / zu i ≤ K)
    -- (C3)
    (wt : X → Y → ℝ) (hwt : ∀ x v, 0 ≤ wt x v)
    (hC3 : ∀ i, zD i ≤ below wt (A i) (y i))
    (Q : ℝ) (hQ : 0 < Q) :
    ∑ i ∈ univ.filter (fun i => zu i ≤ Q * zD i), lam i ≤
      15 * (∑ x, ∑ v, wt x v) / Q + Q ^ 2 / k * (K * Fintype.card X) := by
  classical
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  -- exceptional nodes for a key, and the highest ones
  let exc : Y → Finset (Finset X) := fun v =>
    nodes.filter fun a => k ≤ a.card ∧ Q * a.card / k < below wt a v
  let top : Y → Finset (Finset X) := fun v =>
    (exc v).filter fun a => ∀ b ∈ exc v, a ⊆ b → a = b
  have top_disj : ∀ v, ∀ a ∈ top v, ∀ b ∈ top v, a ≠ b → Disjoint a b := by
    intro v a ha b hb hab
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    rcases lam_nodes a (mem_filter.1 ha1).1 b (mem_filter.1 hb1).1 with h | h | h
    · exact absurd (ha2 b hb1 h) hab
    · exact absurd (hb2 a ha1 h).symm hab
    · exact h
  have top_above : ∀ v, ∀ a ∈ exc v, ∃ b ∈ top v, a ⊆ b := by
    intro v a ha
    obtain ⟨b, hb, hmax⟩ := ((exc v).filter fun b => a ⊆ b).exists_max_image Finset.card
      ⟨a, mem_filter.2 ⟨ha, Subset.refl a⟩⟩
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    refine ⟨b, mem_filter.2 ⟨hb1, fun c hc hbc => ?_⟩, hb2⟩
    exact eq_of_subset_of_card_le hbc (hmax c (mem_filter.2 ⟨hc, hb2.trans hbc⟩))
  -- charges in a kept subtree
  let cov : I → Prop := fun i => ∃ a ∈ top (y i), A i ⊆ a
  let cellsOf : Y → Finset X → Finset (Γ × ℕ × S) := fun v a =>
    (univ.filter fun i => y i = v ∧ A i ⊆ a).image cell
  have part_mono : ∀ {a b : Finset X} (g : Γ), a ⊆ b → part grp a g ⊆ part grp b g :=
    fun g h => filter_subset_filter _ h
  have count : ∀ v, ∀ a ∈ top v, ((cellsOf v a).card : ℝ) ≤ 15 * below wt a v / Q := by
    intro v a ha
    have haE := (mem_filter.1 ha).1
    obtain ⟨haN, -, hW⟩ := mem_filter.1 haE
    have h := cells_in_node grp rk k hk a (hint a haN) (rest v) (hrest v) (cellsOf v a) (by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
      obtain ⟨-, hv, hsub⟩ := mem_filter.1 hi
      obtain ⟨x, hx, h1, h2⟩ := hfirst i
      exact ⟨(hbig i).trans (card_le_card (part_mono _ hsub)), hv ▸ hkey i,
        x, part_mono _ hsub hx, h1, h2⟩)
    refine h.trans ?_
    rw [le_div_iff₀ hQ]
    have h3 : 15 * (a.card : ℝ) / k * Q = 15 * (Q * a.card / k) := by ring
    rw [h3]
    linarith
  have covered : ∑ i ∈ univ.filter cov, lam i ≤ 15 * (∑ x, ∑ v, wt x v) / Q := by
    let C : Finset (Γ × ℕ × S) := univ.biUnion fun v => (top v).biUnion fun a => cellsOf v a
    have h1 : ∑ i ∈ univ.filter cov, lam i ≤ ∑ c ∈ C, ∑ i ∈ univ.filter (fun i => cell i = c), lam i := by
      have hmap : ∀ i ∈ univ.filter cov, cell i ∈ C := by
        intro i hi
        obtain ⟨a, ha, hs⟩ := (mem_filter.1 hi).2
        exact mem_biUnion.2 ⟨y i, mem_univ _, mem_biUnion.2 ⟨a, ha,
          mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, rfl, hs⟩, rfl⟩⟩⟩
      rw [← sum_fiberwise_of_maps_to hmap]
      refine sum_le_sum fun c _ => sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hlam i
      intro i hi
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
    have h2 : ∑ c ∈ C, ∑ i ∈ univ.filter (fun i => cell i = c), lam i ≤ C.card := by
      refine (sum_le_sum fun c _ => hcell c).trans ?_
      simp
    have h3 : (C.card : ℝ) ≤ ∑ v, ∑ a ∈ top v, ((cellsOf v a).card : ℝ) := by
      have : C.card ≤ ∑ v, ∑ a ∈ top v, (cellsOf v a).card :=
        card_biUnion_le.trans (sum_le_sum fun v _ => card_biUnion_le)
      exact_mod_cast this
    have h4 : ∀ v, ∑ a ∈ top v, below wt a v ≤ ∑ x, wt x v := by
      intro v
      unfold below
      rw [← sum_biUnion (fun a ha b hb hab => top_disj v a ha b hb hab)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hwt x v
    calc ∑ i ∈ univ.filter cov, lam i ≤ ∑ v, ∑ a ∈ top v, ((cellsOf v a).card : ℝ) :=
          h1.trans (h2.trans h3)
      _ ≤ ∑ v, ∑ a ∈ top v, 15 * below wt a v / Q :=
          sum_le_sum fun v _ => sum_le_sum fun a ha => count v a ha
      _ = 15 / Q * ∑ v, ∑ a ∈ top v, below wt a v := by
          rw [mul_sum]
          refine sum_congr rfl fun v _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by ring
      _ ≤ 15 / Q * ∑ v, ∑ x, wt x v := by
          have : (0:ℝ) ≤ 15 / Q := by positivity
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => h4 v) this
      _ = 15 * (∑ x, ∑ v, wt x v) / Q := by rw [sum_comm]; ring
  -- the other charges
  have other : ∑ i ∈ (univ.filter fun i => zu i ≤ Q * zD i).filter (fun i => ¬ cov i), lam i ≤
      Q ^ 2 / k * (K * Fintype.card X) := by
    have small : ∀ i, zu i ≤ Q * zD i → ¬ cov i → lam i ≤ Q ^ 2 / k * ((A i).card * (lam i / zu i)) := by
      intro i h1 h2
      have hcard : k ≤ (A i).card := (hbig i).trans (card_le_card (filter_subset _ _))
      have hne : A i ∉ exc (y i) := fun h => h2 (top_above _ _ h)
      have hW : below wt (A i) (y i) ≤ Q * (A i).card / k := by
        by_contra hcon
        push_neg at hcon
        exact hne (mem_filter.2 ⟨hA i, hcard, hcon⟩)
      have h3 : zu i ≤ Q ^ 2 / k * (A i).card := by
        calc zu i ≤ Q * zD i := h1
          _ ≤ Q * (Q * (A i).card / k) := mul_le_mul_of_nonneg_left ((hC3 i).trans hW) hQ.le
          _ = Q ^ 2 / k * (A i).card := by ring
      have h4 : lam i = zu i * (lam i / zu i) := by
        have := (hzu i).ne'
        field_simp
      calc lam i = zu i * (lam i / zu i) := h4
        _ ≤ Q ^ 2 / k * (A i).card * (lam i / zu i) :=
            mul_le_mul_of_nonneg_right h3 (div_nonneg (hlam i) (hzu i).le)
        _ = _ := by ring
    have dbl : ∑ i, ((A i).card : ℝ) * (lam i / zu i) =
        ∑ x, ∑ i ∈ univ.filter (fun i => x ∈ A i), lam i / zu i := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      simp
    calc _ ≤ ∑ i ∈ (univ.filter fun i => zu i ≤ Q * zD i).filter (fun i => ¬ cov i),
            Q ^ 2 / k * ((A i).card * (lam i / zu i)) := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨h1, h2⟩ := mem_filter.1 hi
          exact small i (mem_filter.1 h1).2 h2
      _ ≤ ∑ i, Q ^ 2 / k * ((A i).card * (lam i / zu i)) := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ?_
          have := div_nonneg (hlam i) (hzu i).le
          positivity
      _ = Q ^ 2 / k * ∑ x, ∑ i ∈ univ.filter (fun i => x ∈ A i), lam i / zu i := by
          rw [← mul_sum, dbl]
      _ ≤ Q ^ 2 / k * ∑ _x : X, K := by
          have : (0:ℝ) ≤ Q ^ 2 / k := by positivity
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hC2 x) this
      _ = Q ^ 2 / k * (K * Fintype.card X) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
  rw [← sum_filter_add_sum_filter_not (univ.filter fun i => zu i ≤ Q * zD i) cov]
  refine add_le_add (le_trans ?_ covered) other
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hlam i
  intro i hi
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩

end Attractor
