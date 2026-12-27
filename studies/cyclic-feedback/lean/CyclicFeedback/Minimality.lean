import CyclicFeedback.Example

/-! Every feedback vertex set of the example is at least as large as the cycle. -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
variable {d Bn : ℕ}
lemma fib {α : Type*} (Z : Finset α) (f : α → ℕ) (U : Finset ℕ) : ∑ j ∈ U, (Z.filter fun a => f a = j).card ≤ Z.card := by
  rw [← card_biUnion]
  · refine card_le_card fun a ha => ?_
    rw [mem_biUnion] at ha; obtain ⟨j, _, h⟩ := ha; exact (mem_filter.1 h).1
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro a h1 h2; exact hij ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
/-- a nondecreasing sequence changes rarely -/
lemma changes (a : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, a j ≤ a (j+1)) : ((range n).filter fun j => a j ≠ a (j+1)).card + a 0 ≤ a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih fun j hj => h j (by omega)
    have := h n (by omega)
    rw [range_add_one, filter_insert]
    split_ifs with h1
    · rw [card_insert_of_notMem (by simp)]; omega
    · omega
/-- the block of a vertex -/
def blk : GV d Bn → ℕ
  | .cyc b _ _ => b
  | .ent b _ _ _ => b
  | .nod b _ _ _ => b
  | .win b _ _ _ _ => b
  | .lon b _ _ _ => b
/-- the transition of a vertex on an arc of the network -/
def trn : GV d Bn → ℕ
  | .win _ j _ _ _ => j
  | .lon _ j _ _ => j
  | _ => 0
def isArc : GV d Bn → Prop
  | .win _ _ _ _ _ => True
  | .lon _ _ _ _ => True
  | _ => False
section
variable {Z : Finset (GV d Bn)} (hZ : FVS (GA d Bn) Z) (b : Fin Bn)
/-- the marks of groups with a vertex left -/
noncomputable def QQ (Z : Finset (GV d Bn)) (b : Fin Bn) : Finset ℕ := ((univ : Finset (Fin (DD d 1))).filter fun m => ∃ ρ, GV.cyc b m ρ ∉ Z).image fun m : Fin (DD d 1) => mrk d (m:ℕ)
/-- walks that avoid `Z` -/
def Av (Z : Finset (GV d Bn)) : GV d Bn → GV d Bn → Prop := Relation.TransGen (On (GA d Bn) Zᶜ)
/-- group `m` reaches the node `(j, x)` -/
def At (Z : Finset (GV d Bn)) (b : Fin Bn) (j : ℕ) (x : Fin d → ℕ) (m : ℕ) : Prop :=
  ∃ (g : Fin (DD d 1)) (ρ : Fin (Rg d)), mrk d g = m ∧ GV.cyc b g ρ ∉ Z ∧ ∀ (hj : j < Jt d + 1) (hx : x ∈ Box d) (i : Fin (Hb d)), GV.nod b ⟨j, hj⟩ ⟨x, hx⟩ i ∉ Z → Av Z (.cyc b g ρ) (.nod b ⟨j, hj⟩ ⟨x, hx⟩ i)
lemma arc {v w : GV d Bn} (hv : v ∉ Z) (hw : w ∉ Z) (h : GA d Bn v w) : On (GA d Bn) Zᶜ v w := ⟨mem_compl.2 hv, mem_compl.2 hw, h⟩
/-- a full class of `n` copies is not inside a smaller set -/
lemma survivor {n : ℕ} (Y : Finset (GV d Bn)) (hY : Y.card < n) (f : Fin n → GV d Bn) (hf : Function.Injective f) (hfY : ∀ i, f i ∈ Z → f i ∈ Y) : ∃ i, f i ∉ Z := by
  by_contra hc
  push Not at hc
  have : (univ.image f).card ≤ Y.card := card_le_card fun x hx => by
    rw [mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact hfY i (hc i)
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at this; omega
variable {b}
variable (hsm : (Z.filter fun v => blk v = b ∧ ¬ isCyc v).card < Hb d)
include hsm
lemma sur_nod (j : Fin (Jt d + 1)) (x : {x // x ∈ Box d}) : ∃ i, GV.nod b j x i ∉ Z :=
  survivor _ hsm (fun i => GV.nod b j x i) (fun i i' h => by simpa using h) fun i h => mem_filter.2 ⟨h, rfl, by simp [isCyc]⟩
lemma sur_ent (m : Fin (DD d 1)) (l : Fin (Hb d)) : ∃ i, GV.ent b m l i ∉ Z :=
  survivor _ hsm (fun i => GV.ent b m l i) (fun i i' h => by simpa using h) fun i h => mem_filter.2 ⟨h, rfl, by simp [isCyc]⟩
lemma at_zero (hd : 0 < d) {m : ℕ} (hm : m ∈ QQ Z b) : At Z b 0 (fun _ => m) m := by
  unfold QQ at hm; rw [mem_image] at hm
  obtain ⟨g, hg, rfl⟩ := hm
  obtain ⟨ρ, hρ⟩ := (mem_filter.1 hg).2
  refine ⟨g, ρ, rfl, hρ, fun hj hx i hi => ?_⟩
  have H0 := Hb_pos hd
  have chain : ∀ l (hl : l < Hb d) i, GV.ent b g ⟨l, hl⟩ i ∉ Z → Av Z (.cyc b g ρ) (.ent b g ⟨l, hl⟩ i) := by
    intro l
    induction l with
    | zero => intro hl i hi; exact Relation.TransGen.single (arc hρ hi ⟨rfl, rfl, rfl⟩)
    | succ l ih =>
      intro hl i hi
      obtain ⟨i', hi'⟩ := sur_ent hsm g ⟨l, by omega⟩
      exact (ih (by omega) i' hi').tail (arc hi' hi ⟨rfl, rfl, rfl⟩)
  obtain ⟨i', hi'⟩ := sur_ent hsm g ⟨Hb d - 1, by omega⟩
  exact (chain _ _ i' hi').tail (arc hi' hi ⟨rfl, by simp only; omega, rfl, rfl⟩)
lemma at_step {j m : ℕ} {x y : Fin d → ℕ} (hj : j < Jt d) (hx : x ∈ Box d) (hxy : x ≤ y) (h : At Z b j x m) : At Z b (j+1) y m := by
  obtain ⟨g, ρ, h1, h2, h3⟩ := h
  refine ⟨g, ρ, h1, h2, fun hj' hy i hi => ?_⟩
  obtain ⟨i', hi'⟩ := sur_nod hsm ⟨j, by omega⟩ ⟨x, hx⟩
  exact (h3 (by omega) hx i' hi').tail (arc hi' hi ⟨rfl, rfl, hxy⟩)
include hZ
/-- group `m` cannot reach a node below its exit -/
lemma at_low {m : ℕ} {x : Fin d → ℕ} (hx : x ∈ Box d) (hxm : x ≤ fun _ => m - 1) : ∀ n j, n + j + 1 = Jt d → ¬ At Z b j x m := by
  intro n
  induction n generalizing x with
  | zero =>
    intro j hj h
    have m1 : 1 ≤ m - 1 ∧ m - 1 ≤ KK d := by
      obtain ⟨g, _, h1, _⟩ := h
      have := mem_MM.1 (mrk_mem g); rw [h1] at this; have := DD_pos (d := d) 1; unfold KK; omega
    have hb : (fun _ : Fin d => m - 1) ∈ Box d := by unfold Box; rw [Fintype.mem_piFinset]; intro _; exact mem_Icc.2 m1
    obtain ⟨g, ρ, h1, h2, h3⟩ := at_step hsm (by omega) hx hxm h
    obtain ⟨i, hi⟩ := sur_nod hsm ⟨j+1, by omega⟩ ⟨_, hb⟩
    refine hZ (.cyc b g ρ) ((h3 (by omega) hb i hi).tail (arc hi h2 ⟨rfl, by simp only; omega, by rw [h1]⟩))
  | succ n ih => intro j hj h; exact ih hx hxm (j+1) (by omega) (at_step hsm (by omega) hx le_rfl h)
omit hZ hsm in
/-- the largest group that reaches a node -/
noncomputable def Fj (Z : Finset (GV d Bn)) (b : Fin Bn) (j : ℕ) (x : Fin d → ℕ) : ℕ := max 1 (((MM d).filter fun m => At Z b j x m).sup id)
omit hZ hsm in
lemma le_Fj {j m : ℕ} {x : Fin d → ℕ} (h : At Z b j x m) : m ≤ Fj Z b j x := by
  have hm : m ∈ MM d := by obtain ⟨g, _, h1, _⟩ := h; rw [← h1]; exact mrk_mem g
  exact le_max_of_le_right (le_sup (f := id) (mem_filter.2 ⟨hm, h⟩))
omit hZ hsm in
lemma Fj_at {j : ℕ} {x : Fin d → ℕ} (h : 1 < Fj Z b j x) : At Z b j x (Fj Z b j x) := by
  unfold Fj at h ⊢
  have h1 : 1 < ((MM d).filter fun m => At Z b j x m).sup id := by
    rcases lt_max_iff.1 h with h | h
    · omega
    · exact h
  have ne : ((MM d).filter fun m => At Z b j x m).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h2; rw [h2] at h1; simp at h1
  obtain ⟨m, hm, h2⟩ := exists_mem_eq_sup _ ne id
  rw [max_eq_right h1.le, h2]; exact (mem_filter.1 hm).2
omit hZ hsm in
lemma Fj_le (j : ℕ) (x : Fin d → ℕ) : Fj Z b j x ≤ KK d :=
  max_le KK_pos (Finset.sup_le fun m hm => (mem_MM.1 (mem_filter.1 hm).1).2)
omit hZ in
lemma Fj_step {j : ℕ} {x y : Fin d → ℕ} (hj : j < Jt d) (hx : x ∈ Box d) (hxy : x ≤ y) : Fj Z b j x ≤ Fj Z b (j+1) y := by
  by_cases h : 1 < Fj Z b j x
  · exact le_Fj (at_step hsm hj hx hxy (Fj_at h))
  · exact (not_lt.1 h).trans (le_max_left _ _)
/-- a transition at which nothing changes gives a selector -/
lemma sel_of_still {j : ℕ} (hd : 0 < d) (hj : j < Jt d) (hst : ∀ x ∈ Box d, Fj Z b j x = Fj Z b (j+1) x) : SelQ d (fun x => Fj Z b j (cl x)) (QQ Z b) where
  mono := by
    intro x y hxy
    have h : cl x ≤ cl y := fun j => by have : x j ≤ y j := hxy j; show max 1 (min (x j) (KK d)) ≤ max 1 (min (y j) (KK d)); omega
    show Fj Z b j (cl x) ≤ Fj Z b j (cl y)
    rw [hst _ (cl_mem y)]; exact Fj_step hsm hj (cl_mem x) h
  diag := by
    intro m hm
    have m2 : m ∈ MM d := by unfold QQ at hm; rw [mem_image] at hm; obtain ⟨g, _, rfl⟩ := hm; exact mrk_mem g
    have m1 := mem_MM.1 m2
    have hb : (fun _ : Fin d => m) ∈ Box d := by unfold Box; rw [Fintype.mem_piFinset]; intro _; exact mem_Icc.2 ⟨by omega, m1.2⟩
    show Fj Z b j (cl _) = m
    rw [cl_eq hb]
    have ge : ∀ j, j ≤ Jt d → At Z b j (fun _ => m) m := by
      intro j; induction j with
      | zero => intro _; exact at_zero hsm hd hm
      | succ j ih => intro hj; exact at_step hsm (by omega) hb le_rfl (ih (by omega))
    refine le_antisymm ?_ (le_Fj (ge j hj.le))
    by_contra hc
    have h1 := Fj_at (Z := Z) (b := b) (j := j) (x := fun _ => m) (by omega)
    exact at_low hZ hsm hb (fun _ => by simp only; omega) (Jt d - j - 1) j (by omega) h1
  low := by
    intro a h1 h2
    have hb : (fun _ : Fin d => a) ∈ Box d := by unfold Box; rw [Fintype.mem_piFinset]; intro _; exact mem_Icc.2 ⟨h1, h2⟩
    show Fj Z b j (cl _) ≤ a
    rw [cl_eq hb]
    by_contra hc
    have h3 := Fj_at (Z := Z) (b := b) (j := j) (x := fun _ => a) (by omega)
    exact at_low hZ hsm hb (fun _ => by simp only; omega) (Jt d - j - 1) j (by omega) h3
  bdd := fun x => Fj_le _ _
/-- the deleted vertices on arcs at a still transition -/
lemma still_cost {j : ℕ} (hd : 0 < d) (hB : 0 < Bn) (hj : j < Jt d) (hst : ∀ x ∈ Box d, Fj Z b j x = Fj Z b (j+1) x) (hQ : (QQ Z b).Nonempty) :
    4 * (Nw d * d * (QQ Z b).card) ≤ (((Z.filter fun v => blk v = b ∧ ¬ isCyc v).filter isArc).filter fun v => trn v = j).card := by
  have S := sel_of_still hZ hsm hd hj hst
  have QM : QQ Z b ⊆ MM d := by intro m hm; unfold QQ at hm; rw [mem_image] at hm; obtain ⟨g, _, rfl⟩ := hm; exact mrk_mem g
  have qpos : 0 < qw d Bn := by
    unfold qw Jt Nw
    have h1 : 0 < (Box d).card := card_pos.2 ⟨_, cl_mem (fun _ => 1)⟩
    have h2 := KK_pos (d := d); have h4 := DD_pos (d := d) 1
    have h3 : 0 < Fintype.card (Fin (2*d) → Fin 16) := Fintype.card_pos
    positivity
  by_cases hq : DD d 1 ≤ d * (QQ Z b).card
  · -- many marks: window arcs
    have key := many_jumpsQ hd S QM hq
    obtain ⟨JP, hJP⟩ : ∃ JP : Finset {t // t ∈ Tr d}, JP = univ.filter fun t => Fj Z b j (pr t.1).2 < Fj Z b j (pr t.1).1 := ⟨_, rfl⟩
    have cnt1 : ∑ m ∈ QQ Z b, ∑ ω, (JJ (fun x => Fj Z b j (cl x)) m ω).card ≤ JP.card := by
      have e1 : JP.card = ((Tr d).filter fun t => Fj Z b j (pr t).2 < Fj Z b j (pr t).1).card := by
        rw [hJP, card_filter, card_filter, ← sum_coe_sort (Tr d)]
      rw [e1, card_filter]; unfold Tr; rw [sum_product]
      refine le_trans ?_ (sum_le_sum_of_subset QM)
      refine sum_le_sum fun m hm => ?_
      rw [sum_product]
      refine sum_le_sum fun ω _ => ?_
      rw [← card_filter]; unfold JJ
      refine card_le_card fun z hz => ?_
      rw [mem_filter] at hz ⊢
      refine ⟨hz.1, ?_⟩
      have h2 : Fj Z b j (cl (XX m ω z)) < Fj Z b j (cl (XX m ω (z+1))) := hz.2
      rw [cl_eq (XX_mem (QM hm) ω z), cl_eq (XX_mem (QM hm) ω (z+1))] at h2
      exact h2
    -- on each such arc a full layer is deleted
    have lay : ∀ t ∈ JP, ∃ l, ∀ i, GV.win b ⟨j, hj⟩ t l i ∈ Z := by
      intro t ht
      by_contra hc
      push Not at hc
      rw [hJP, mem_filter] at ht
      have t1 := mem_Tr.1 t.2
      have bx : (pr t.1).1 ∈ Box d := XX_mem t1.1 _ _
      have bz : (pr t.1).2 ∈ Box d := XX_mem t1.1 _ _
      have big : 1 < Fj Z b j (pr t.1).1 := lt_of_le_of_lt (le_max_left _ _) ht.2
      obtain ⟨g, ρ, h1, h2, h3⟩ := Fj_at big
      obtain ⟨i0, hi0⟩ := sur_nod hsm ⟨j, by omega⟩ ⟨_, bx⟩
      have st := h3 (by omega) bx i0 hi0
      have chain : ∀ l (hl : l < qw d Bn) i, GV.win b ⟨j, hj⟩ t ⟨l, hl⟩ i ∉ Z → Av Z (.cyc b g ρ) (.win b ⟨j, hj⟩ t ⟨l, hl⟩ i) := by
        intro l
        induction l with
        | zero => intro hl i hi; exact st.tail (arc hi0 hi ⟨rfl, rfl, rfl, rfl⟩)
        | succ l ih =>
          intro hl i hi
          obtain ⟨i', hi'⟩ := hc ⟨l, by omega⟩
          exact (ih (by omega) i' hi').tail (arc hi' hi ⟨rfl, rfl, rfl, rfl⟩)
      have at2 : At Z b (j+1) (pr t.1).2 (Fj Z b j (pr t.1).1) := by
        refine ⟨g, ρ, h1, h2, fun hj' hx i hi => ?_⟩
        obtain ⟨i', hi'⟩ := hc ⟨qw d Bn - 1, by omega⟩
        exact (chain _ _ i' hi').tail (arc hi' hi ⟨rfl, rfl, by simp only; omega, rfl⟩)
      have := le_Fj at2
      rw [← hst _ bz] at this; omega
    haveI : Nonempty (Fin (qw d Bn)) := ⟨⟨0, qpos⟩⟩
    choose! L hL using lay
    have inj : (JP ×ˢ (univ : Finset (Fin 8))).card ≤ (((Z.filter fun v => blk v = b ∧ ¬ isCyc v).filter isArc).filter fun v => trn v = j).card := by
      refine card_le_card_of_injOn (fun p => GV.win b ⟨j, hj⟩ p.1 (L p.1) p.2) ?_ ?_
      · rintro ⟨t, i⟩ hp
        rw [mem_coe, mem_product] at hp
        rw [mem_coe, mem_filter, mem_filter, mem_filter]
        exact ⟨⟨⟨hL t hp.1 i, rfl, by simp [isCyc]⟩, trivial⟩, rfl⟩
      · rintro ⟨t, i⟩ _ ⟨t', i'⟩ _ h
        simp only [GV.win.injEq] at h
        simp only [Prod.mk.injEq]; exact ⟨h.2.2.1, h.2.2.2.2⟩
    rw [card_product, card_univ, Fintype.card_fin] at inj
    have e2 : (QQ Z b).card * Fintype.card (Fin (2*d) → Fin 16) * d = Nw d * d * (QQ Z b).card := by unfold Nw; ring
    rw [e2] at key; omega
  · -- few marks: the long arc
    push Not at hq
    have lay : ∃ l, ∀ i, GV.lon b ⟨j, hj⟩ l i ∈ Z := by
      by_contra hc
      push Not at hc
      obtain ⟨m, hm⟩ := hQ
      have m1 := mem_MM.1 (QM hm)
      have D1 := DD_pos (d := d) 1
      have hb : (fun _ : Fin d => m) ∈ Box d := by unfold Box; rw [Fintype.mem_piFinset]; intro _; exact mem_Icc.2 ⟨by omega, m1.2⟩
      have hK : (fun _ : Fin d => KK d) ∈ Box d := by unfold Box; rw [Fintype.mem_piFinset]; intro _; exact mem_Icc.2 ⟨KK_pos, le_rfl⟩
      have h1b : (fun _ : Fin d => 1) ∈ Box d := by unfold Box; rw [Fintype.mem_piFinset]; intro _; exact mem_Icc.2 ⟨le_rfl, KK_pos⟩
      have f1 : Fj Z b j (fun _ => m) = m := by have h : Fj Z b j (cl (fun _ => m)) = m := S.diag m hm; rwa [cl_eq hb] at h
      have f2 : m ≤ Fj Z b j (fun _ => KK d) := by
        rw [hst _ hK]; refine le_trans (le_of_eq f1.symm) (Fj_step hsm hj hb fun _ => m1.2)
      have big : 1 < Fj Z b j (fun _ => KK d) := by omega
      obtain ⟨g, ρ, h1, h2, h3⟩ := Fj_at big
      obtain ⟨i0, hi0⟩ := sur_nod hsm ⟨j, by omega⟩ ⟨_, hK⟩
      have st := h3 (by omega) hK i0 hi0
      have qd : 0 < qw d Bn * d := Nat.mul_pos qpos hd
      have chain : ∀ l (hl : l < qw d Bn * d) i, GV.lon b ⟨j, hj⟩ ⟨l, hl⟩ i ∉ Z → Av Z (.cyc b g ρ) (.lon b ⟨j, hj⟩ ⟨l, hl⟩ i) := by
        intro l
        induction l with
        | zero => intro hl i hi; exact st.tail (arc hi0 hi ⟨rfl, rfl, rfl, rfl⟩)
        | succ l ih =>
          intro hl i hi
          obtain ⟨i', hi'⟩ := hc ⟨l, by omega⟩
          exact (ih (by omega) i' hi').tail (arc hi' hi ⟨rfl, rfl, rfl⟩)
      have at2 : At Z b (j+1) (fun _ => 1) (Fj Z b j (fun _ => KK d)) := by
        refine ⟨g, ρ, h1, h2, fun hj' hx i hi => ?_⟩
        obtain ⟨i', hi'⟩ := hc ⟨qw d Bn * d - 1, by omega⟩
        exact (chain _ _ i' hi').tail (arc hi' hi ⟨rfl, rfl, by simp only; omega, rfl⟩)
      have h4 := le_Fj at2
      rw [← hst _ h1b] at h4
      have h5 : Fj Z b j (cl (fun _ => 1)) ≤ 1 := S.low 1 le_rfl (by have := KK_pos (d := d); unfold KK at this; omega)
      rw [cl_eq h1b] at h5; omega
    obtain ⟨l, hl⟩ := lay
    have inj : (univ : Finset (Fin (8 * DD d 1 * Nw d))).card ≤ (((Z.filter fun v => blk v = b ∧ ¬ isCyc v).filter isArc).filter fun v => trn v = j).card := by
      refine card_le_card_of_injOn (fun i => GV.lon b ⟨j, hj⟩ l i) ?_ ?_
      · intro i _
        rw [mem_coe, mem_filter, mem_filter, mem_filter]
        exact ⟨⟨⟨hl i, rfl, by simp [isCyc]⟩, trivial⟩, rfl⟩
      · intro i _ i' _ h; simpa using h
    rw [card_univ, Fintype.card_fin] at inj
    have := Nat.mul_le_mul_left (Nw d) hq.le
    have e3 : Nw d * (d * (QQ Z b).card) = Nw d * d * (QQ Z b).card := by ring
    have e4 : 8 * DD d 1 * Nw d = 8 * (Nw d * DD d 1) := by ring
    rw [e4] at inj; rw [e3] at this; omega
/-- **The cost of a block.** -/
lemma net_cost (hd : 0 < d) (hB : 0 < Bn) (hQ : (QQ Z b).Nonempty) : 2 * (Rg d * (QQ Z b).card) ≤ (Z.filter fun v => blk v = b ∧ ¬ isCyc v).card := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun j => ∑ x ∈ Box d, Fj Z b j x := ⟨_, rfl⟩
  have mon : ∀ j < Jt d, a j ≤ a (j+1) := by
    intro j hj; rw [ha]; exact sum_le_sum fun x hx => Fj_step hsm hj hx le_rfl
  have ch := changes a (Jt d) mon
  have top : a (Jt d) ≤ (Box d).card * KK d := by
    rw [ha]; refine (sum_le_card_nsmul _ _ _ fun x _ => Fj_le _ _).trans ?_; rw [smul_eq_mul]
  have still : ∀ j < Jt d, a j = a (j+1) → ∀ x ∈ Box d, Fj Z b j x = Fj Z b (j+1) x := by
    intro j hj h; rw [ha] at h
    exact (sum_eq_sum_iff_of_le fun x hx => Fj_step hsm hj hx le_rfl).1 h
  obtain ⟨U, hU⟩ : ∃ U, U = (range (Jt d)).filter fun j => ¬ a j ≠ a (j+1) := ⟨_, rfl⟩
  have cU : (Box d).card * KK d ≤ U.card := by
    have := card_filter_add_card_filter_not (s := range (Jt d)) (fun j => a j ≠ a (j+1))
    rw [card_range, ← hU] at this
    have e : Jt d = 2 * ((Box d).card * KK d) := rfl
    omega
  have f1 := fib ((Z.filter fun v => blk v = b ∧ ¬ isCyc v).filter isArc) trn U
  have f2 : U.card * (4 * (Nw d * d * (QQ Z b).card)) ≤ ∑ j ∈ U, (((Z.filter fun v => blk v = b ∧ ¬ isCyc v).filter isArc).filter fun v => trn v = j).card := by
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun j hj => ?_
    rw [hU, mem_filter, mem_range, not_not] at hj
    exact still_cost hZ hsm hd hB hj.1 (still j hj.1 hj.2) hQ
  have f3 := card_filter_le (Z.filter fun v => blk v = b ∧ ¬ isCyc v) isArc
  refine le_trans ?_ (f2.trans (f1.trans f3))
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ cU)
  unfold Rg Jt; ring
end
/-- **Every feedback vertex set is at least as large as the cycle.** -/
theorem min_L (hd : 0 < d) (hB : 0 < Bn) : MinFVS (GA d Bn) (SC d Bn) := by
  refine ⟨fvs_L hd, fun Z hZ => ?_⟩
  -- one block
  have block : ∀ b : Fin Bn, Hb d ≤ (Z.filter fun v => blk v = b).card := by
    intro b
    have sp : (Z.filter fun v => blk v = b ∧ isCyc v).card + (Z.filter fun v => blk v = b ∧ ¬ isCyc v).card = (Z.filter fun v => blk v = b).card := by
      have := card_filter_add_card_filter_not (s := Z.filter fun v => blk v = b) isCyc
      rw [filter_filter, filter_filter] at this; exact this
    by_cases hsm : (Z.filter fun v => blk v = b ∧ ¬ isCyc v).card < Hb d
    swap
    · omega
    -- cycle vertices of groups that are gone
    have cQ : (QQ Z b).card = ((univ : Finset (Fin (DD d 1))).filter fun m => ∃ ρ, GV.cyc b m ρ ∉ Z).card := by
      unfold QQ; rw [card_image_of_injective]; intro m m' h; have h1 : DD d 1 + 1 + (m:ℕ) = DD d 1 + 1 + m' := h; exact Fin.ext (by omega)
    have cc : (DD d 1 - (QQ Z b).card) * Rg d ≤ (Z.filter fun v => blk v = b ∧ isCyc v).card := by
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (DD d 1)))) (fun m => ∃ ρ, GV.cyc b m ρ ∉ Z)
      rw [card_univ, Fintype.card_fin, ← cQ] at h1
      have h2 : (((univ : Finset (Fin (DD d 1))).filter fun m => ¬ ∃ ρ, GV.cyc b m ρ ∉ Z) ×ˢ (univ : Finset (Fin (Rg d)))).card ≤ (Z.filter fun v => blk v = b ∧ isCyc v).card := by
        refine card_le_card_of_injOn (fun p => GV.cyc b p.1 p.2) ?_ ?_
        · rintro ⟨m, ρ⟩ hp
          rw [mem_coe, mem_product, mem_filter] at hp
          have h3 := hp.1.2; push Not at h3
          rw [mem_coe, mem_filter]; exact ⟨h3 ρ, rfl, trivial⟩
        · rintro ⟨m, ρ⟩ _ ⟨m', ρ'⟩ _ h
          simp only [GV.cyc.injEq] at h; simp only [Prod.mk.injEq]; exact h.2
      rw [card_product, card_univ, Fintype.card_fin] at h2
      rw [show DD d 1 - (QQ Z b).card = _ from (Nat.eq_sub_of_add_eq' h1).symm]; exact h2
    have cQ2 : (QQ Z b).card ≤ DD d 1 := by rw [cQ]; exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
    have e : Hb d = (DD d 1 - (QQ Z b).card) * Rg d + Rg d * (QQ Z b).card := by
      unfold Hb; rw [mul_comm (Rg d), ← Nat.add_mul, Nat.sub_add_cancel cQ2]
    by_cases hQ : (QQ Z b).Nonempty
    · have := net_cost hZ hsm hd hB hQ; omega
    · rw [not_nonempty_iff_eq_empty] at hQ
      rw [hQ, card_empty, mul_zero, add_zero] at e; rw [hQ, card_empty] at cc; omega
  have cS : (SC d Bn).card ≤ Gl d Bn := by
    have h1 : (SC d Bn).card ≤ (range (Gl d Bn)).card := by
      refine card_le_card_of_injOn (fun v => match v with | .cyc b m r => pos d b m r | _ => 0) ?_ ?_
      · intro v hv; rw [mem_coe, mem_SC] at hv
        rcases v with ⟨b, m, r⟩ | _ | _ | _ | _
        · exact mem_coe.2 (mem_range.2 (pos_lt b m r))
        all_goals exact absurd hv (by simp [isCyc])
      · intro v hv w hw h
        rw [mem_coe, mem_SC] at hv hw
        rcases v with ⟨b, m, r⟩ | _ | _ | _ | _
        · rcases w with ⟨b', m', r'⟩ | _ | _ | _ | _
          · simp only [pos] at h
            have hR := Rg_pos hd; have hH := Hb_pos hd
            have k1 : ∀ (m : Fin (DD d 1)) (r : Fin (Rg d)), (m:ℕ) * Rg d + r < Hb d := by
              intro m r
              have := Nat.mul_le_mul_right (Rg d) (Nat.succ_le_of_lt m.2); have := r.2
              unfold Hb; rw [Nat.succ_mul] at *; omega
            have sp : ∀ {a b c d P : ℕ}, c < P → d < P → a * P + c = b * P + d → a = b ∧ c = d := by
              intro a b c d P hc hd h
              have hP : 0 < P := by omega
              have h1 : (a * P + c) / P = a := by rw [mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hc, add_zero]
              have h2 : (b * P + d) / P = b := by rw [mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hd, add_zero]
              have : a = b := by rw [← h1, h, h2]
              subst this; exact ⟨rfl, by omega⟩
            obtain ⟨e1, e2⟩ := sp (k1 m r) (k1 m' r') (by rw [← add_assoc, ← add_assoc]; exact h)
            obtain ⟨e3, e4⟩ := sp r.2 r'.2 e2
            rw [Fin.ext e1, Fin.ext e3, Fin.ext e4]
          all_goals exact absurd hw (by simp [isCyc])
        all_goals exact absurd hv (by simp [isCyc])
    rwa [card_range] at h1
  refine cS.trans ?_
  have f := fib Z blk (range Bn)
  refine le_trans ?_ f
  rw [show Gl d Bn = (range Bn).card * Hb d by rw [card_range]; rfl, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun b hb => block ⟨b, mem_range.1 hb⟩
end CyclicFeedback
