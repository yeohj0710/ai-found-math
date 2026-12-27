import DirectedDecomposition.Weights

/-! Choice of the deleted set for one colour (section 6). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]

lemma sum_le_frac {I : Type*} [Fintype I] {f : I → ℝ} {m X : ℝ} (hX : 0 < X) (hm : 0 ≤ m) (hc : (Fintype.card I : ℝ) ≤ X) (hf : ∀ i, f i ≤ m / X) :
    ∑ i, f i ≤ m := by
  calc _ ≤ ∑ i : I, m / X := sum_le_sum fun i _ => hf i
    _ = Fintype.card I * (m / X) := by simp
    _ ≤ X * (m / X) := mul_le_mul_of_nonneg_right hc (div_nonneg hm hX.le)
    _ = m := by field_simp

lemma sum_le_frac' {I : Type*} [Fintype I] {f : I → ℝ} {e m X : ℝ} (hX : 0 < X) (hm : 0 ≤ m) (hc : (Fintype.card I : ℝ) + 1 ≤ X) (hf : ∀ i, f i ≤ m / X)
    (he : e ≤ m / X) : ∑ i, f i + e ≤ m := by
  calc _ ≤ ∑ i : I, m / X + m / X := add_le_add (sum_le_sum fun i _ => hf i) he
    _ = (Fintype.card I + 1) * (m / X) := by simp; ring
    _ ≤ X * (m / X) := mul_le_mul_of_nonneg_right hc (div_nonneg hm hX.le)
    _ = m := by field_simp

theorem choose_D {G : V → V → Prop} {k g n b b' rs h : ℕ} {Xc lam τ J : ℝ} {sz sz' Mb M' ms ki ks bs es : ℕ → ℝ}
    {q q' bp : ι → ℕ → ℕ → ℝ} {c : ι} (H : NumK k g n b b' rs h Xc lam τ J sz sz' Mb M' ms ki ks bs es (q c))
    (hk : Fintype.card ι = k) (hX : (1 + 2^k + 3 * (k * (2^k * 2^k)) : ℝ) ≤ Xc)
    {F : ι → Finset V} {β : ι → V → Finset V} (hsz : ∀ B, ((FB F B).card : ℝ) ≤ sz B.card)
    (hsp : Split G (HL G g (β c) b) univ (F c))
    (hP : ∀ a, a ≠ c → NumP k Xc ((8 * h + 10) * lam) sz sz' ki es (q a) (q' a) (bp a))
    (hpr : ∀ a B₁ B₂, a ∉ B₁ → a ∉ B₂ → pr (β a) (FB F B₁) (FB F B₂) ≤ q a B₁.card B₂.card) :
    ∃ (D E : Finset V) (βc : V → Finset V), Disjoint D (FB F {c}ᶜ) ∧ Disjoint E (FB F {c}ᶜ) ∧ Split G (HL G g βc b') univ (F c ∪ (D ∪ E)) ∧
      (∀ B, c ∉ B → ∀ v, ((FB F B ∩ βc v).card : ℝ) ≤ M' B.card) ∧
      (∀ B, c ∉ B → B ≠ {c}ᶜ → ((E ∩ FB F B).card : ℝ) ≤ es B.card) ∧
      ∀ ξ : Xi c, Phi (wp F β c ξ) (wu F β c ξ) D ≤ wb c bs bp ξ := by
  have hXc := H.hXc
  have hkc : ((k - 1 : ℕ)) = ({c}ᶜ : Finset ι).card := by rw [card_compl, card_singleton, hk]
  have hI2 : (Fintype.card (Ix c) : ℝ) ≤ 2^k := by have := card_Ix c; rw [hk] at this; exact_mod_cast this
  have hQ2 : (Fintype.card (Qx c) : ℝ) ≤ k * (2^k * 2^k) := by have := card_Qx c; rw [hk] at this; exact_mod_cast this
  have hq0 : (0:ℝ) ≤ k * (2^k * 2^k) := by positivity
  have hI1 : (Fintype.card (Ix c) : ℝ) + 1 ≤ Xc := by linarith
  have hI : (Fintype.card (Ix c) : ℝ) ≤ Xc := by linarith
  have hXi : (Fintype.card (Xi c) : ℝ) ≤ Xc := by
    have : Fintype.card (Xi c) = Fintype.card (Ix c) + (Fintype.card (Qx c) + (Fintype.card (Qx c) + Fintype.card (Qx c))) := by
      simp only [Xi, Fintype.card_sum]
    rw [this]; push_cast; linarith
  have hwb : ∀ ξ : Xi c, 0 < wb c bs bp ξ := by
    rintro (i | x | x | x)
    · exact H.hbs _
    · exact (hP _ x.2.1).pos _ _
    · exact (hP _ x.2.1).pos _ _
    · exact (hP _ x.2.1).pos _ _
  have hn0 : (0:ℝ) < n := by exact_mod_cast H.hn
  set P := FB F {c}ᶜ with hPdef
  have hPs : (P.card : ℝ) ≤ sz (k-1) := by rw [hkc]; exact hsz _
  set d : Dat V (Ix c) := { G := G, Y := fun i => FB F i.1, P := P, A₀ := univ.filter (fun v => ((P ∩ β c v).card : ℝ) ≤ n), t := true, p := fun x y => ∑ ξ, wp F β c ξ x y / wb c bs bp ξ, κ := fun y => ∑ ξ, wk F c ki ξ y / wb c bs bp ξ, g := g, b₁ := b - 8 * n, rs := rs, ω := 4 * n, n := n, b' := b', Ms := fun i => ms i.1.card, κs := fun i => ks i.1.card, κi := fun i => ki i.1.card, Mb := fun i => Mb i.1.card, M' := fun i => M' i.1.card, θs := ms (k-1), J := J, O := n, s := sz (k-1), θ' := M' (k-1), lam := lam, τ := τ, Tν := 2^h } with hd
  have hb8 : b - 8 * n + 2 * (4 * n) = b := by have := H.hb; omega
  have hok : d.Ok :=
    {
      hp := fun x y => sum_nonneg fun ξ _ => div_nonneg (wp_nonneg ξ x y) (hwb ξ).le
      hκ := fun y => sum_nonneg fun ξ _ => div_nonneg (wk_nonneg H.hki ξ y) (hwb ξ).le
      hκi := fun i => H.hki _
      hpp := by
        intro L hL
        show T (fun x y => ∑ ξ, wp F β c ξ x y / wb c bs bp ξ) L L ≤ ∑ y ∈ L, ∑ ξ, wk F c ki ξ y / wb c bs bp ξ
        rw [T_multi, sum_comm]
        refine sum_le_sum fun ξ _ => ?_
        rw [← sum_div]; exact div_le_div_of_nonneg_right (wk_pp H.hki L hL ξ) (hwb ξ).le
      hκs := fun i => (H.hks _).le
      hnum := by
        refine fun z _ => ⟨fun i => H.hks _, ?_⟩
        have h1 : ∑ i : Ix c, ms i.1.card / ks i.1.card ≤ n := sum_le_frac hXc hn0.le hI fun i => by
          rw [div_le_div_iff₀ (H.hks _) hXc]; linarith [H.w2 i.1.card]
        have h2 : ((2 * n : ℕ) : ℝ) < ((b - 8 * n : ℕ) : ℝ) := by exact_mod_cast H.hb2
        push_cast at h2
        show ms (k-1) + ∑ i : Ix c, ms i.1.card / ks i.1.card < ((b - 8 * n : ℕ) : ℝ)
        linarith [H.hmM (k-1), H.hMn]
      hMs := fun i => H.hmM _
      hθs := H.hmM _
      hM' := fun i => H.hM' _
      hθ' := H.hM' _
      hb1 := by have := H.hb; show b' + 4 * n ≤ b - 8 * n; omega
      hb2 := by have := H.hb; have := H.hrs; show b' + 4 * n ≤ rs; omega
      hJ := H.hJ, hlam := H.hlam, hτ := H.hτ, hpow := H.hpow
      hω := by
        have h1 : ∑ i : Ix c, Mb i.1.card / ki i.1.card ≤ n := sum_le_frac hXc hn0.le hI fun i => by
          rw [div_le_div_iff₀ (H.hki _) hXc]; linarith [H.w1 i.1.card]
        have h2 : sz (k-1) / J ≤ n := by rw [div_le_iff₀ H.hJ]; exact H.hsJ
        show (n:ℝ) + n + sz (k-1) / J + ∑ i : Ix c, Mb i.1.card / ki i.1.card ≤ ((4 * n : ℕ) : ℝ)
        push_cast; linarith
      hrad := by have := H.hrad; show 4 * rs + 6 * (4 * n) + 1 < g; omega }
  have h2h : (0:ℝ) < 2^h := by positivity
  have hnu : d.nu univ ≤ 2^h := by
    show ∑ i : Ix c, ((FB F i.1 ∩ univ).card : ℝ) / M' i.1.card + ((P ∩ univ).card : ℝ) / M' (k-1) ≤ 2^h
    refine sum_le_frac' hXc h2h.le hI1 (fun i => ?_) ?_
    · rw [inter_univ, div_le_div_iff₀ (H.hM' _) hXc]
      have := mul_le_mul_of_nonneg_left (hsz i.1) hXc.le
      linarith [H.v1 i.1.card]
    · rw [inter_univ, div_le_div_iff₀ (H.hM' _) hXc]
      have := mul_le_mul_of_nonneg_left hPs hXc.le
      linarith [H.v1 (k-1)]
  have hq := hpr c
  have hcP : c ∉ ({c}ᶜ : Finset ι) := by simp
  have hcr : ∀ B, c ∉ B → ((FB F B ∩ d.Cr (β c)).card : ℝ) ≤ Mb B.card := by
    intro B hB
    have hsub : FB F B ∩ d.Cr (β c) ⊆ univ.biUnion fun i : Ix c => (FB F B).filter fun z => Mb i.1.card < ((FB F i.1 ∩ β c z).card : ℝ) := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_inter.mp hv
      obtain ⟨-, i, h3⟩ := mem_filter.mp h2
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨h1, h3⟩⟩
    have h1 : ((FB F B ∩ d.Cr (β c)).card : ℝ) ≤ ∑ i : Ix c, (((FB F B).filter fun z => Mb i.1.card < ((FB F i.1 ∩ β c z).card : ℝ)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    refine h1.trans (sum_le_frac hXc (H.hMb _).le hI fun i => ?_)
    have h2 := pr_markov (β := β c) (X := FB F B) (Z := FB F i.1) (m := Mb i.1.card)
    have h3 := h2.trans (hq B i.1 hB i.2.1)
    have h4 := mul_le_mul_of_nonneg_left h3 hXc.le
    rw [le_div_iff₀ hXc]
    refine le_of_mul_le_mul_right ?_ (H.hMb i.1.card)
    linarith [H.cr B.card i.1.card]
  have hso : d.StepOk (β c) h :=
    { ok := hok, hMs0 := fun i => H.hms _, hθs0 := H.hms _
      hA := fun v => by simp [hd]
      hPs := hPs
      hPO := by
        have e : P \ univ.filter (fun v => ((P ∩ β c v).card : ℝ) ≤ n) = P.filter fun v => (n:ℝ) < ((P ∩ β c v).card : ℝ) := by
          ext v; simp [not_le]
        show (((P \ univ.filter (fun v => ((P ∩ β c v).card : ℝ) ≤ n)).card : ℕ) : ℝ) ≤ n
        rw [e]
        have h2 := (pr_markov (β := β c) (X := P) (Z := P) (m := (n:ℝ))).trans (hq _ _ hcP hcP)
        rw [← hkc] at h2
        have h3 := H.cr (k-1) (k-1)
        have h5 : (1:ℝ) ≤ Xc := by have : (0:ℝ) ≤ 2^k := by positivity
                                   linarith
        have h0 : 0 ≤ q c (k-1) (k-1) := le_trans (mul_nonneg (Nat.cast_nonneg _) hn0.le) h2
        have h4 : Mb (k-1) * Mb (k-1) ≤ n * n := mul_le_mul H.hMbn H.hMbn (H.hMb _).le hn0.le
        refine le_of_mul_le_mul_right ?_ hn0
        nlinarith
      hν1 := hnu, hν3 := hnu
      hν4 := by
        show ∑ i : Ix c, ((FB F i.1 ∩ univ).card : ℝ) / ms i.1.card + ((P ∩ univ).card : ℝ) / ms (k-1) ≤ 1 / τ
        have hτ := H.hτ
        refine sum_le_frac' hXc (by positivity) hI1 (fun i => ?_) ?_
        · rw [inter_univ, div_div, div_le_div_iff₀ (H.hms _) (by positivity)]
          have := mul_le_mul_of_nonneg_left (hsz i.1) (show 0 ≤ Xc * τ by positivity)
          linarith [H.v2 i.1.card]
        · rw [inter_univ, div_div, div_le_div_iff₀ (H.hms _) (by positivity)]
          have := mul_le_mul_of_nonneg_left hPs (show 0 ≤ Xc * τ by positivity)
          linarith [H.v2 (k-1)]
      hν5 := by show (2:ℝ)^h ≤ 1 / τ; rw [le_div_iff₀ H.hτ]; exact H.v3
      hτ1 := H.hτ1
      hc1 := fun i => hcr i.1 i.2.1
      hc2 := by have := hcr _ hcP; rw [← hkc] at this; exact this.trans H.hMbn }
  have hlam := H.hlam
  have hA0 : 0 ≤ (8 * (h:ℝ) + 10) * lam := by positivity
  have hJ0 := H.hJ
  have hk0 : 0 ≤ (4 * (h:ℝ) + 1) * d.J := by show 0 ≤ (4 * (h:ℝ) + 1) * J; positivity
  have hold : ∀ X, HL G g (β c) b X → d.Sol X ((8 * h + 10) * lam) ((4 * h + 1) * d.J * d.nu X) := by
    rintro X (hX | ⟨t, hX⟩)
    · exact Solv.leaf hok.hp hok.hκ hok.hκs hA0 (mul_nonneg hk0 (Dat.nu_nonneg hok X)) (Or.inl hX)
    · have hso' : ({ d with t := t } : Dat V (Ix c)).StepOk (β c) h := { hso with ok := { hok with } }
      refine Dat.region_step hso' X fun v hv => ?_
      show ball G t X v (b - 8 * n + 2 * (4 * n)) ⊆ β c v
      rw [hb8]; exact hX v hv
  obtain ⟨D, -, ⟨E, -, hEP, hEc, hDP, hS⟩, hcost⟩ := Dat.split_step hok hA0 hk0 hold hsp
    (fun y => ∑ ξ, wu F β c ξ y / wb c bs bp ξ) (fun y => sum_nonneg fun ξ _ => div_nonneg (wu_nonneg ξ y) (hwb ξ).le)
  obtain ⟨βc, hsm, hspl⟩ := Split.nameH (d := d) (fun i => (H.hM' _).le) (H.hM' _).le hS
  refine ⟨D, E, βc, hDP, hEP, hspl, ?_, ?_, ?_⟩
  · intro B hB v
    by_cases hBc : B = {c}ᶜ
    · subst hBc; rw [← hkc]; exact (hsm v).2
    · exact (hsm v).1 ⟨B, hB, hBc⟩
  · intro B hB hBc
    rw [inter_comm]
    refine (hEc ⟨B, hB, hBc⟩).trans (le_trans ?_ (H.e1 B.card))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnu hk0) (H.hks _).le
  · have h1 : ∑ ξ : Xi c, Phi (wp F β c ξ) (wu F β c ξ) D / wb c bs bp ξ ≤ 1 := by
      rw [← Phi_multi]
      refine le_trans hcost ?_
      show Psi (fun x y => ∑ ξ, wp F β c ξ x y / wb c bs bp ξ) (fun y => ∑ ξ, wk F c ki ξ y / wb c bs bp ξ) ((8 * h + 10) * lam) (fun y => ∑ ξ, wu F β c ξ y / wb c bs bp ξ) univ ≤ 1
      rw [Psi_multi]
      refine sum_le_frac hXc zero_le_one hXi fun ξ => ?_
      have := w_psi hk hXc hA0 H.hbs H.hki H.s1 hsz hP hpr ξ
      rw [div_le_iff₀ (hwb ξ)]; refine this.trans (le_of_eq ?_); ring
    intro ξ
    have h2 := single_le_sum (f := fun ξ : Xi c => Phi (wp F β c ξ) (wu F β c ξ) D / wb c bs bp ξ)
      (fun ξ _ => div_nonneg (Phi_nonneg (wp_nonneg ξ) (wu_nonneg ξ) D) (hwb ξ).le) (mem_univ ξ)
    have h3 := h2.trans h1
    rwa [div_le_one (hwb ξ)] at h3

end Decomp
