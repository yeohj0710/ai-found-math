import DirectedDecomposition.Choice

/-! Effect of one colour step on the whole state (section 6). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]

/-- the part of a new set `X` that comes to lie in `F_B` when `X` is added to `F_c` -/
noncomputable def ex (F : ι → Finset V) (c : ι) (X : Finset V) (B : Finset ι) : Finset V := if c ∈ B then X ∩ Yc F c B else ∅

lemma FB_update {F : ι → Finset V} {c : ι} {X : Finset V} {B : Finset ι} :
    FB (Function.update F c (F c ∪ X)) B = FB F B ∪ ex F c X B := by
  ext v
  by_cases hc : c ∈ B
  · simp only [ex, hc, if_true, mem_union, mem_inter, Yc, mem_FB]
    constructor
    · intro h
      have h1 := h c hc
      rw [Function.update_self, mem_union] at h1
      have h2 : ∀ b ∈ B.erase c, v ∈ F b := fun b hb => by
        have := h b (mem_of_mem_erase hb); rwa [Function.update_of_ne (ne_of_mem_erase hb)] at this
      rcases h1 with h1 | h1
      · left; intro b hb
        by_cases hbc : b = c
        · rw [hbc]; exact h1
        · exact h2 b (mem_erase.mpr ⟨hbc, hb⟩)
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩) b hb
      · by_cases hbc : b = c
        · rw [hbc, Function.update_self]; exact mem_union_left _ (h c hc)
        · rw [Function.update_of_ne hbc]; exact h b hb
      · by_cases hbc : b = c
        · rw [hbc, Function.update_self]; exact mem_union_right _ h1
        · rw [Function.update_of_ne hbc]; exact h2 b (mem_erase.mpr ⟨hbc, hb⟩)
  · simp only [ex, hc, if_false, union_empty]
    rw [FB_congr (F' := F)]
    intro b hb
    exact Function.update_of_ne (fun h => hc (by rw [← h]; exact hb)) _ _

lemma ex_union {F : ι → Finset V} {c : ι} {X X' : Finset V} {B : Finset ι} : ex F c (X ∪ X') B = ex F c X B ∪ ex F c X' B := by
  unfold ex; split_ifs
  · exact union_inter_distrib_right _ _ _
  · simp

/-- one colour step for the whole state -/
theorem kstep {G : V → V → Prop} {k g n b b' rs h : ℕ} {Xc lam τ J : ℝ} {sz sz' Mb M' ms ki ks bs es : ℕ → ℝ}
    {q q' bp : ι → ℕ → ℕ → ℝ} {c : ι} (H : NumK k g n b b' rs h Xc lam τ J sz sz' Mb M' ms ki ks bs es (q c))
    (hk : Fintype.card ι = k) (hX : (1 + 2^k + 3 * (k * (2^k * 2^k)) : ℝ) ≤ Xc)
    {F : ι → Finset V} {β : ι → V → Finset V} (hF : FB F univ = ∅) (hsz : ∀ B, ((FB F B).card : ℝ) ≤ sz B.card)
    (hsp : Split G (HL G g (β c) b) univ (F c))
    (hP : ∀ a, a ≠ c → NumP k Xc ((8 * h + 10) * lam) sz sz' ki es (q a) (q' a) (bp a))
    (hpr : ∀ a B₁ B₂, a ∉ B₁ → a ∉ B₂ → pr (β a) (FB F B₁) (FB F B₂) ≤ q a B₁.card B₂.card) :
    ∃ (Fc : Finset V) (βc : V → Finset V), FB (Function.update F c Fc) univ = ∅ ∧
      (∀ B, ((FB (Function.update F c Fc) B).card : ℝ) ≤ sz' B.card) ∧
      Split G (HL G g βc b') univ Fc ∧
      (∀ B, c ∉ B → ∀ v, ((FB (Function.update F c Fc) B ∩ βc v).card : ℝ) ≤ M' B.card) ∧
      (∀ B, c ∉ B → ((FB (Function.update F c Fc) B).card : ℝ) ≤ sz B.card) ∧
      ∀ a, a ≠ c → ∀ B₁ B₂, a ∉ B₁ → a ∉ B₂ →
        pr (β a) (FB (Function.update F c Fc) B₁) (FB (Function.update F c Fc) B₂) ≤ q' a B₁.card B₂.card := by
  obtain ⟨D, E, βc, hDP, hEP, hspl, hsm, hE, hw⟩ := choose_D H hk hX hsz hsp hP hpr
  obtain ⟨hD1, hD2⟩ := w_phi hw
  have hexD : ∀ B, B ≠ univ → c ∈ B → ((ex F c D B).card : ℝ) ≤ bs (B.card - 1) := by
    intro B hB hc
    have : ∃ a, a ∉ B := by by_contra h; exact hB (eq_univ_iff_forall.mpr fun a => by by_contra h'; exact h ⟨a, h'⟩)
    obtain ⟨a, ha⟩ := this
    have h1 := Yc_mem (c := c) (B := B) (a := a) (fun h => ha (h ▸ hc)) ha
    simp only [ex, hc, if_true]
    have := hD1 _ h1.1 h1.2
    rwa [card_erase_of_mem hc] at this
  have hexE : ∀ B, B ≠ univ → c ∈ B → ((ex F c E B).card : ℝ) ≤ es (B.card - 1) := by
    intro B hB hc
    have : ∃ a, a ∉ B := by by_contra h; exact hB (eq_univ_iff_forall.mpr fun a => by by_contra h'; exact h ⟨a, h'⟩)
    obtain ⟨a, ha⟩ := this
    have h1 := Yc_mem (c := c) (B := B) (a := a) (fun h => ha (h ▸ hc)) ha
    simp only [ex, hc, if_true]
    have := hE _ h1.1 h1.2
    rwa [card_erase_of_mem hc] at this
  have hexE' : ∀ B, B ≠ univ → ((ex F c E B).card : ℝ) ≤ ee es B.card := by
    intro B hB
    by_cases hc : c ∈ B
    · have h1 := hexE B hB hc
      obtain ⟨m, hm⟩ : ∃ m, B.card = m + 1 := ⟨B.card - 1, (Nat.sub_add_cancel (card_pos.mpr ⟨c, hc⟩)).symm⟩
      rw [hm] at h1 ⊢; exact h1
    · simp only [ex, hc, if_false, card_empty, Nat.cast_zero]
      cases B.card with
      | zero => exact le_refl _
      | succ m => exact H.hes m
  have hc' : (univ : Finset ι).erase c = {c}ᶜ := by ext a; simp
  have hempty : ∀ X : Finset V, Disjoint X (FB F {c}ᶜ) → ex F c X univ = ∅ := by
    intro X h
    simp only [ex, mem_univ, if_true, Yc, hc']; exact disjoint_iff_inter_eq_empty.mp h
  have huni : FB (Function.update F c (F c ∪ (D ∪ E))) univ = ∅ := by
    rw [FB_update, ex_union, hempty D hDP, hempty E hEP, hF]; simp
  have hszc : ∀ B, c ∉ B → FB (Function.update F c (F c ∪ (D ∪ E))) B = FB F B := by
    intro B hB; rw [FB_update]; simp [ex, hB]
  have hsz' : ∀ B, ((FB (Function.update F c (F c ∪ (D ∪ E))) B).card : ℝ) ≤ sz' B.card := by
    intro B
    by_cases hB : B = univ
    · rw [hB, huni]; simp; exact (H.hsz _).trans (H.s2 _)
    · by_cases hc : c ∈ B
      · obtain ⟨m, hm⟩ : ∃ m, B.card = m + 1 := ⟨B.card - 1, (Nat.sub_add_cancel (card_pos.mpr ⟨c, hc⟩)).symm⟩
        have h1 := hexD B hB hc
        have h2 := hexE B hB hc
        have h3 := hsz B
        have h4 := H.s3 m
        rw [hm] at h1 h2 h3 ⊢
        rw [FB_update, ex_union]
        have : ((FB F B ∪ (ex F c D B ∪ ex F c E B)).card : ℝ) ≤ (FB F B).card + ((ex F c D B).card + (ex F c E B).card) := by
          exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
        simp only [Nat.add_sub_cancel] at h1 h2
        linarith
      · rw [hszc B hc]; exact (hsz B).trans (H.s2 _)
  refine ⟨F c ∪ (D ∪ E), βc, huni, hsz', hspl, fun B hB v => by rw [hszc B hB]; exact hsm B hB v, fun B hB => by rw [hszc B hB]; exact hsz B, ?_⟩
  intro a hac B₁ B₂ ha1 ha2
  have hB1 : B₁ ≠ univ := fun h => ha1 (h ▸ mem_univ a)
  have hB2 : B₂ ≠ univ := fun h => ha2 (h ▸ mem_univ a)
  have hpos := (hP a hac).pos B₁.card B₂.card
  obtain ⟨w1, w2, w3⟩ := hD2 a B₁ B₂ hac ha1 ha2
  have t1 : pr (β a) (FB F B₁) (ex F c D B₂) ≤ bp a B₁.card B₂.card := by
    by_cases hc : c ∈ B₂
    · simp only [ex, hc, if_true]; exact w1 hc
    · simp only [ex, hc, if_false]; simp [pr]; exact hpos.le
  have t2 : pr (β a) (ex F c D B₁) (FB F B₂) ≤ bp a B₁.card B₂.card := by
    by_cases hc : c ∈ B₁
    · simp only [ex, hc, if_true]; exact w2 hc
    · simp only [ex, hc, if_false]; simp [pr]; exact hpos.le
  have t3 : pr (β a) (ex F c D B₁) (ex F c D B₂) ≤ bp a B₁.card B₂.card := by
    by_cases hc : c ∈ B₁
    · by_cases hc2 : c ∈ B₂
      · simp only [ex, hc, hc2, if_true]; exact w3 hc hc2
      · simp only [ex, hc2, if_false]; simp [pr]; exact hpos.le
    · simp only [ex, hc, if_false]; simp [pr]; exact hpos.le
  have hsz1 := hsz' B₁
  have hsz2 := hsz' B₂
  have e1 := hexE' B₁ hB1
  have e2 := hexE' B₂ hB2
  set Z1 := FB (Function.update F c (F c ∪ (D ∪ E))) B₁ with hZ1
  set Z2 := FB (Function.update F c (F c ∪ (D ∪ E))) B₂ with hZ2
  have d1 : Z1 = (FB F B₁ ∪ ex F c D B₁) ∪ ex F c E B₁ := by rw [hZ1, FB_update, ex_union, union_assoc]
  have d2 : Z2 = (FB F B₂ ∪ ex F c D B₂) ∪ ex F c E B₂ := by rw [hZ2, FB_update, ex_union, union_assoc]
  have hss : FB F B₂ ∪ ex F c D B₂ ⊆ Z2 := by rw [d2]; exact subset_union_left
  have hss1 : FB F B₁ ∪ ex F c D B₁ ⊆ Z1 := by rw [d1]; exact subset_union_left
  have a1 : pr (β a) Z1 Z2 ≤ pr (β a) (FB F B₁ ∪ ex F c D B₁) Z2 + pr (β a) (ex F c E B₁) Z2 := by
    conv_lhs => rw [d1]
    exact pr_unionl
  have a2 : pr (β a) (FB F B₁ ∪ ex F c D B₁) Z2 ≤ pr (β a) (FB F B₁ ∪ ex F c D B₁) (FB F B₂ ∪ ex F c D B₂) + pr (β a) (FB F B₁ ∪ ex F c D B₁) (ex F c E B₂) := by
    conv_lhs => rw [d2]
    exact pr_unionr
  have a3 : pr (β a) (FB F B₁ ∪ ex F c D B₁) (FB F B₂ ∪ ex F c D B₂) ≤
      pr (β a) (FB F B₁) (FB F B₂) + pr (β a) (FB F B₁) (ex F c D B₂) + (pr (β a) (ex F c D B₁) (FB F B₂) + pr (β a) (ex F c D B₁) (ex F c D B₂)) :=
    pr_unionl.trans (add_le_add pr_unionr pr_unionr)
  have hs0 : 0 ≤ sz' B₁.card := le_trans (Nat.cast_nonneg _) hsz1
  have a4 : pr (β a) (ex F c E B₁) Z2 ≤ ee es B₁.card * sz' B₂.card :=
    pr_le_mul.trans (mul_le_mul e1 hsz2 (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) e1))
  have a5 : pr (β a) (FB F B₁ ∪ ex F c D B₁) (ex F c E B₂) ≤ sz' B₁.card * ee es B₂.card :=
    pr_le_mul.trans (mul_le_mul (le_trans (by exact_mod_cast card_le_card hss1) hsz1) e2 (Nat.cast_nonneg _) hs0)
  have a6 := hpr a B₁ B₂ ha1 ha2
  linarith [(hP a hac).p3 B₁.card B₂.card]

end Decomp
