import CyclicFeedback.LinearUpper
import CyclicFeedback.Selector

/-! Levels in the layered network: how often one connection can lower a coordinate. -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
variable {d : ℕ}
/-- number of terminals before padding -/
def KK (d : ℕ) : ℕ := 2 * DD d 1
/-- the box of all `d`-tuples with entries in `1..k` -/
def Box (d : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Icc 1 (KK d)
/-- the window `X_z` -/
def XX (m : ℕ) (ω : Fin (2*d) → Fin 16) (z : ℕ) : Fin d → ℕ := fun j => mk ω m (2*d) (z + j + 1)
/-- the random choices: mark, parts, window -/
def Tr (d : ℕ) : Finset (ℕ × (Fin (2*d) → Fin 16) × ℕ) := MM d ×ˢ (univ : Finset (Fin (2*d) → Fin 16)) ×ˢ range d
/-- the step from a window to the previous one -/
def pr (t : ℕ × (Fin (2*d) → Fin 16) × ℕ) : (Fin d → ℕ) × (Fin d → ℕ) := (XX t.1 t.2.1 (t.2.2+1), XX t.1 t.2.1 t.2.2)
/-- arcs upwards -/
noncomputable def Fw (d : ℕ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) := (Box d ×ˢ Box d).filter fun e => e.1 ≤ e.2 ∧ e.1 ≠ e.2
/-- arcs from a window to the previous one -/
noncomputable def Rv (d : ℕ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) := ((Tr d).image pr).filter fun e => e.1 ≠ e.2
noncomputable def EL (d : ℕ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) := Fw d ∪ Rv d
/-- costs: one upwards, the probability of the step otherwise -/
noncomputable def cL (d : ℕ) (e : (Fin d → ℕ) × (Fin d → ℕ)) : ℝ := if e.1 ≤ e.2 then 1 else (∑ t ∈ Tr d, if pr t = e then (1:ℝ) else 0) / (Tr d).card
/-- lengths: zero upwards, `1/d` otherwise -/
noncomputable def lL (d : ℕ) (e : (Fin d → ℕ) × (Fin d → ℕ)) : ℝ := if e.1 ≤ e.2 then 0 else 1/d
/-- terminals: constant tuples -/
def uL (d K : ℕ) (i : Fin K) : Fin d → ℕ := fun _ => i + 1
lemma pr_le (t : ℕ × (Fin (2*d) → Fin 16) × ℕ) : (pr t).2 ≤ (pr t).1 := fun j => mk_mono (by omega)
lemma mk_mem {m : ℕ} (hm : m ∈ MM d) (ω : Fin (2*d) → Fin 16) (i t : ℕ) : 1 ≤ mk ω m i t ∧ mk ω m i t ≤ KK d := by
  have h := mem_MM.1 hm
  have := DD_anti (d := d) (st_pos (ω := ω) t)
  unfold mk KK; split_ifs <;> omega
lemma XX_mem {m : ℕ} (hm : m ∈ MM d) (ω : Fin (2*d) → Fin 16) (z : ℕ) : XX m ω z ∈ Box d := by
  unfold Box; rw [Fintype.mem_piFinset]; intro j; rw [mem_Icc]; exact mk_mem hm ω _ _
lemma mem_Tr {t : ℕ × (Fin (2*d) → Fin 16) × ℕ} : t ∈ Tr d ↔ t.1 ∈ MM d ∧ t.2.2 < d := by
  unfold Tr; rw [mem_product, mem_product, mem_range]; simp
lemma Rv_not_le {e : (Fin d → ℕ) × (Fin d → ℕ)} (he : e ∈ Rv d) : ¬ e.1 ≤ e.2 := by
  intro h
  unfold Rv at he; rw [mem_filter, mem_image] at he
  obtain ⟨⟨t, _, rfl⟩, h2⟩ := he
  exact h2 (le_antisymm h (pr_le t))
lemma Tr_card : (Tr d).card = DD d 1 * Fintype.card (Fin (2*d) → Fin 16) * d := by
  unfold Tr MM; rw [card_product, card_product, card_map, card_range, card_range, card_univ, mul_assoc]
lemma Tr_pos (hd : 0 < d) : 0 < (Tr d).card := by
  rw [Tr_card]; exact Nat.mul_pos (Nat.mul_pos (DD_pos _) Fintype.card_pos) hd
/-- number of entries at most `a` -/
def cnt (a : ℕ) (x : Fin d → ℕ) : ℕ := ∑ j, if x j ≤ a then 1 else 0
lemma cnt_anti (a : ℕ) {x y : Fin d → ℕ} (h : x ≤ y) : cnt a y ≤ cnt a x := by
  refine sum_le_sum fun j _ => ?_
  have : x j ≤ y j := h j
  split_ifs <;> omega
lemma cnt_pr (a : ℕ) (t : ℕ × (Fin (2*d) → Fin 16) × ℕ) : cnt a (pr t).2 ≤ cnt a (pr t).1 + 1 := by
  obtain ⟨m, ω, z⟩ := t
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, g = fun s => if mk ω m (2*d) (z + s + 1) ≤ a then 1 else 0 := ⟨_, rfl⟩
  have e1 : cnt a (pr (m, ω, z)).2 = ∑ j ∈ range d, g j := by
    rw [← Fin.sum_univ_eq_sum_range]; simp only [hg]; rfl
  have e2 : cnt a (pr (m, ω, z)).1 = ∑ j ∈ range d, g (j+1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => g (j+1))]
    refine sum_congr rfl fun j _ => ?_
    simp only [hg]; show (if mk ω m (2*d) (z+1+j+1) ≤ a then 1 else 0) = _
    rw [show z+1+j.1+1 = z+(j.1+1)+1 by ring]
  have e3 := sum_range_succ g d
  rw [sum_range_succ'] at e3
  have e4 : g 0 ≤ 1 := by rw [hg]; dsimp only; split_ifs <;> omega
  omega
lemma walk_cnt (hd : 0 < d) (a : ℕ) {x y : Fin d → ℕ} {r : ℝ} (h : Walk (EL d) (lL d) x y r) : (cnt a y : ℝ) ≤ cnt a x + d * r := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  induction h with
  | nil => simp
  | @step v w r _ he ih =>
    unfold EL at he; rw [mem_union] at he
    rcases he with he | he
    · unfold Fw at he; rw [mem_filter] at he
      have h1 : (cnt a w : ℝ) ≤ cnt a v := by exact_mod_cast cnt_anti a he.2.1
      have : lL d (v, w) = 0 := if_pos he.2.1
      rw [this]; linarith
    · have : lL d (v, w) = 1/d := if_neg (Rv_not_le he)
      rw [this]
      unfold Rv at he; rw [mem_filter, mem_image] at he
      obtain ⟨⟨t, _, ht⟩, _⟩ := he
      have h1 := cnt_pr a t
      rw [ht] at h1
      have h2 : (cnt a w : ℝ) ≤ cnt a v + 1 := by exact_mod_cast h1
      have : (d:ℝ) * (r + 1/d) = d * r + 1 := by field_simp
      rw [this]; linarith
theorem feasible_L (hd : 0 < d) (K : ℕ) : Feasible (EL d) (uL d K) (lL d) := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨fun e _ => ?_, fun i j hij r h => ?_⟩
  · unfold lL; split_ifs
    · exact le_rfl
    · positivity
  · have := walk_cnt hd (j+1) h
    have h1 : cnt (j+1) (uL d K j) = d := by simp [cnt, uL]
    have h2 : cnt (j+1) (uL d K i) = 0 := by
      have := Fin.lt_def.1 hij
      refine sum_eq_zero fun s _ => if_neg ?_
      show ¬ ((i:ℕ) + 1 ≤ j + 1); omega
    rw [h1, h2, Nat.cast_zero, zero_add] at this
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hdr
    linarith
theorem cost_pos {e : (Fin d → ℕ) × (Fin d → ℕ)} (he : e ∈ EL d) : 0 < cL d e := by
  unfold cL; split_ifs with h
  · norm_num
  · unfold EL at he; rw [mem_union] at he
    rcases he with he | he
    · unfold Fw at he; rw [mem_filter] at he; exact absurd he.2.1 h
    · unfold Rv at he; rw [mem_filter, mem_image] at he
      obtain ⟨⟨t, ht, ht2⟩, _⟩ := he
      refine div_pos (sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨t, ht, by rw [if_pos ht2]; norm_num⟩) ?_
      exact_mod_cast card_pos.2 ⟨t, ht⟩
theorem lp_L (hd : 0 < d) : ∑ e ∈ EL d, cL d e * lL d e ≤ 1/d := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hM : (0:ℝ) < (Tr d).card := by exact_mod_cast Tr_pos hd
  have h1 : ∀ e ∈ EL d, cL d e * lL d e ≤ (∑ t ∈ Tr d, if pr t = e then (1:ℝ) else 0) * (1/((Tr d).card * d)) := by
    intro e _
    unfold cL lL; split_ifs with h
    · rw [mul_zero]; exact mul_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
    · apply le_of_eq; field_simp
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul, sum_comm]
  have h2 : ∑ t ∈ Tr d, ∑ e ∈ EL d, (if pr t = e then (1:ℝ) else 0) ≤ (Tr d).card := by
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun t _ => ?_).trans (by simp)
    rw [sum_ite_eq]; split_ifs <;> norm_num
  calc _ ≤ ((Tr d).card : ℝ) * (1/((Tr d).card * d)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 1/d := by field_simp
/-- moving a tuple into the box -/
def cl (x : Fin d → ℕ) : Fin d → ℕ := fun j => max 1 (min (x j) (KK d))
lemma KK_pos : 1 ≤ KK d := by have := DD_pos (d := d) 1; unfold KK; omega
lemma cl_mem (x : Fin d → ℕ) : cl x ∈ Box d := by
  unfold Box; rw [Fintype.mem_piFinset]; intro j; rw [mem_Icc]; have := KK_pos (d := d); unfold cl; omega
lemma cl_eq {x : Fin d → ℕ} (h : x ∈ Box d) : cl x = x := by
  unfold Box at h; rw [Fintype.mem_piFinset] at h
  ext j; have := h j; rw [mem_Icc] at this; unfold cl; omega
/-- the largest number of a terminal that reaches `y` after the deletion -/
noncomputable def lab (D : Finset ((Fin d → ℕ) × (Fin d → ℕ))) (y : Fin d → ℕ) : ℕ :=
  ((Icc 1 (KK d)).filter fun a => Reach (EL d \ D) (fun _ => a) y).sup id
lemma lab_mono {D : Finset ((Fin d → ℕ) × (Fin d → ℕ))} {x y : Fin d → ℕ} (h : Reach (EL d \ D) x y) : lab D x ≤ lab D y := by
  refine sup_mono fun a ha => ?_
  rw [mem_filter] at ha ⊢
  exact ⟨ha.1, ha.2.trans h⟩
lemma sel_lab {K : ℕ} (hK : KK d ≤ K) {D : Finset ((Fin d → ℕ) × (Fin d → ℕ))} (hD : IsCut (EL d) (uL d K) D) (hF : ∀ e ∈ Fw d, e ∉ D) :
    Sel d fun x => lab D (cl x) where
  mono := by
    intro x y hxy
    have h : cl x ≤ cl y := fun j => by have : x j ≤ y j := hxy j; show max 1 (min (x j) (KK d)) ≤ max 1 (min (y j) (KK d)); omega
    by_cases he : cl x = cl y
    · show lab D (cl x) ≤ lab D (cl y); rw [he]
    · refine lab_mono (Relation.ReflTransGen.single ?_)
      have hm : (cl x, cl y) ∈ Fw d := by unfold Fw; rw [mem_filter, mem_product]; exact ⟨⟨cl_mem x, cl_mem y⟩, h, he⟩
      rw [mem_sdiff]; exact ⟨by unfold EL; exact mem_union_left _ hm, hF _ hm⟩
  diag := by
    intro a h1 h2
    have hb : (fun _ : Fin d => a) ∈ Box d := by unfold Box; rw [Fintype.mem_piFinset]; intro j; exact mem_Icc.2 ⟨h1, h2⟩
    show lab D (cl _) = a
    rw [cl_eq hb]
    refine le_antisymm (Finset.sup_le fun b hb => ?_) (le_sup (f := id) (mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, Relation.ReflTransGen.refl⟩))
    rw [mem_filter, mem_Icc] at hb
    by_contra hc
    simp only [id] at hc
    have hk : KK d = 2 * DD d 1 := rfl
    refine hD.2 ⟨b-1, by omega⟩ ⟨a-1, by omega⟩ (Fin.lt_def.2 (by simp only; omega)) ?_
    have e1 : uL d K ⟨b-1, by omega⟩ = fun _ => b := by ext; simp only [uL]; omega
    have e2 : uL d K ⟨a-1, by omega⟩ = fun _ => a := by ext; simp only [uL]; omega
    rw [e1, e2]; convert hb.2
  bdd := by
    intro x
    exact Finset.sup_le fun b hb => (mem_Icc.1 (mem_filter.1 hb).1).2
theorem cut_L (hd : 0 < d) {K : ℕ} (hK : KK d ≤ K) {D : Finset ((Fin d → ℕ) × (Fin d → ℕ))} (hD : IsCut (EL d) (uL d K) D) : 1/2 ≤ ∑ e ∈ D, cL d e := by
  have hnn : ∀ e ∈ D, 0 ≤ cL d e := fun e he => (cost_pos (hD.1 he)).le
  by_cases hF : ∀ e ∈ Fw d, e ∉ D
  swap
  · push Not at hF
    obtain ⟨e, he, he2⟩ := hF
    have h1 : cL d e = 1 := by unfold Fw at he; rw [mem_filter] at he; exact if_pos he.2.1
    have := single_le_sum hnn he2
    rw [h1] at this; linarith
  have hM : (0:ℝ) < (Tr d).card := by exact_mod_cast Tr_pos hd
  have S := sel_lab hK hD hF
  have key := many_jumps hd S
  rw [← Tr_card] at key
  -- every rise uses a deleted arc
  have cnt1 : ∑ m ∈ MM d, ∑ ω, (JJ (fun x => lab D (cl x)) m ω).card ≤ ((Tr d).filter fun t => pr t ∈ D).card := by
    rw [card_filter]; unfold Tr; rw [sum_product]
    refine sum_le_sum fun m hm => ?_
    rw [sum_product]
    refine sum_le_sum fun ω _ => ?_
    rw [← card_filter]; unfold JJ
    refine card_le_card fun z hz => ?_
    rw [mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    have h2 : lab D (cl (XX m ω z)) < lab D (cl (XX m ω (z+1))) := hz.2
    rw [cl_eq (XX_mem hm ω z), cl_eq (XX_mem hm ω (z+1))] at h2
    by_contra hc
    refine absurd (lab_mono (D := D) (Relation.ReflTransGen.single ?_)) (not_le.2 h2)
    rw [mem_sdiff]
    refine ⟨?_, hc⟩
    unfold EL Rv
    refine mem_union_right _ (mem_filter.2 ⟨mem_image.2 ⟨(m, ω, z), mem_Tr.2 ⟨hm, mem_range.1 hz.1⟩, rfl⟩, fun h => ?_⟩)
    simp only at h; rw [h] at h2; exact lt_irrefl _ h2
  have h3 : (((Tr d).filter fun t => pr t ∈ D).card : ℝ) / (Tr d).card ≤ ∑ e ∈ D, cL d e := by
    have : ∀ e ∈ D, (∑ t ∈ Tr d, if pr t = e then (1:ℝ) else 0) / (Tr d).card ≤ cL d e := by
      intro e he
      have h4 : ¬ e.1 ≤ e.2 := by
        have := hD.1 he
        unfold EL at this; rw [mem_union] at this
        rcases this with h | h
        · exact absurd he (hF e h)
        · exact Rv_not_le h
      unfold cL; rw [if_neg h4]
    refine le_trans (le_of_eq ?_) (sum_le_sum this)
    rw [← sum_div, sum_comm]
    simp only [sum_ite_eq]
    rw [card_filter]; push_cast; rfl
  refine le_trans ?_ h3
  rw [div_le_div_iff₀ (by norm_num) hM]
  have := key.trans (Nat.mul_le_mul_left 2 cnt1)
  have : ((Tr d).card : ℝ) ≤ 2 * ((Tr d).filter fun t => pr t ∈ D).card := by exact_mod_cast this
  linarith
end CyclicFeedback
