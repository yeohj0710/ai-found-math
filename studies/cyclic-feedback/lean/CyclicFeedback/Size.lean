import CyclicFeedback.Minimality

/-! Number of vertices, isolated vertices and logarithms. -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
/-! ### Size of the example -/
noncomputable def Wd (d : ℕ) : ℕ := d * (1 + DD d 1 * Hb d + (Jt d + 1) * (Box d).card)
lemma card_GV (d Bn : ℕ) : Fintype.card (GV d Bn) = Bn * (DD d 1 * Rg d) + (Bn * (DD d 1 * (Hb d * Hb d)) + (Bn * ((Jt d + 1) * ((Box d).card * Hb d)) +
    (Bn * (Jt d * ((Tr d).card * (qw d Bn * 8))) + Bn * (Jt d * (qw d Bn * d * (8 * DD d 1 * Nw d)))))) := by
  rw [← Fintype.card_congr (show ((Fin Bn × Fin (DD d 1) × Fin (Rg d)) ⊕ (Fin Bn × Fin (DD d 1) × Fin (Hb d) × Fin (Hb d)) ⊕ (Fin Bn × Fin (Jt d + 1) × {x // x ∈ Box d} × Fin (Hb d)) ⊕
    (Fin Bn × Fin (Jt d) × {t // t ∈ Tr d} × Fin (qw d Bn) × Fin 8) ⊕ (Fin Bn × Fin (Jt d) × Fin (qw d Bn * d) × Fin (8 * DD d 1 * Nw d))) ≃ GV d Bn from
  { toFun := fun x => match x with
      | .inl (b, m, r) => .cyc b m r | .inr (.inl (b, m, l, i)) => .ent b m l i | .inr (.inr (.inl (b, j, x, i))) => .nod b j x i
      | .inr (.inr (.inr (.inl (b, j, t, l, i)))) => .win b j t l i | .inr (.inr (.inr (.inr (b, j, l, i)))) => .lon b j l i
    invFun := fun x => match x with
      | .cyc b m r => .inl (b, m, r) | .ent b m l i => .inr (.inl (b, m, l, i)) | .nod b j x i => .inr (.inr (.inl (b, j, x, i)))
      | .win b j t l i => .inr (.inr (.inr (.inl (b, j, t, l, i)))) | .lon b j l i => .inr (.inr (.inr (.inr (b, j, l, i))))
    left_inv := by rintro (⟨b, m, r⟩ | ⟨b, m, l, i⟩ | ⟨b, j, x, i⟩ | ⟨b, j, t, l, i⟩ | ⟨b, j, l, i⟩) <;> rfl
    right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl })]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
lemma size_GV {d Bn : ℕ} (h : Wd d ≤ Gl d Bn) : Fintype.card (GV d Bn) * d ≤ 17 * (Gl d Bn)^2 := by
  have hT : (Tr d).card = DD d 1 * Nw d * d := Tr_card
  have hq := qw_d (d := d) (Bn := Bn)
  have hH : Hb d = DD d 1 * (Jt d * Nw d * d) := rfl
  have hG : Gl d Bn = Bn * Hb d := rfl
  have e : Fintype.card (GV d Bn) * d = 16 * (Gl d Bn * (qw d Bn * d)) + Gl d Bn * Wd d := by
    rw [card_GV, hT, hG]; unfold Wd; rw [hH]; unfold Rg; ring
  rw [e, hq]
  have := Nat.mul_le_mul_left (Gl d Bn) h
  nlinarith
/-- **The example.** For `g ≥ Wd d` there is a digraph of girth at least `g` with at most `68 g² / d` vertices. -/
theorem example_g {d g : ℕ} (hd : 0 < d) (hg : Wd d ≤ g) : ∃ Bn, 0 < Bn ∧ g ≤ Gl d Bn ∧ Fintype.card (GV d Bn) * d ≤ 68 * g^2 := by
  have H0 := Hb_pos hd
  have HW : Hb d ≤ Wd d := by
    unfold Wd
    have h1 : 1 * Hb d ≤ DD d 1 * Hb d := Nat.mul_le_mul_right _ (DD_pos (d := d) 1)
    refine le_trans ?_ (Nat.mul_le_mul_right _ hd); rw [Nat.succ_mul, Nat.zero_mul, Nat.zero_add]; omega
  have e1 := Nat.div_add_mod' g (Hb d); have e2 := Nat.mod_lt g H0
  have eG : Gl d (g / Hb d + 1) = g / Hb d * Hb d + Hb d := by unfold Gl; ring
  refine ⟨g / Hb d + 1, Nat.succ_pos _, by omega, ?_⟩
  have h2 : Gl d (g / Hb d + 1) ≤ 2 * g := by omega
  refine (size_GV (hg.trans (by omega))).trans ?_
  have := Nat.pow_le_pow_left h2 2
  nlinarith
/-! ### Isolated vertices -/
section pad
variable {V W : Type*} [Fintype V] [Fintype W] {G : V → V → Prop}
def pad (W : Type*) (G : V → V → Prop) : V ⊕ W → V ⊕ W → Prop
  | .inl v, .inl w => G v w
  | _, _ => False
lemma pad_step {v : V} {x : V ⊕ W} {r : ℕ} (h : Step (pad W G) (.inl v) x r) : ∃ w, x = .inl w ∧ Step G v w r := by
  induction h with
  | nil => exact ⟨v, rfl, Step.nil⟩
  | @step y z r _ h ih =>
    obtain ⟨w, rfl, h1⟩ := ih
    rcases z with z | z
    · exact ⟨z, rfl, h1.step h⟩
    · exact absurd h (by simp [pad])
lemma pad_girth {g : ℕ} (h : GirthGe G g) : GirthGe (pad W G) g := by
  intro x r hw hr
  rcases x with v | w
  · obtain ⟨w, h1, h2⟩ := pad_step hw
    cases h1; exact h v r h2 hr
  · exfalso
    have : ∀ y r, Step (pad W G) (.inr w) y r → y = .inr w ∧ r = 0 := by
      intro y r h
      induction h with
      | nil => exact ⟨rfl, rfl⟩
      | @step a b r _ h ih => obtain ⟨rfl, _⟩ := ih; exact absurd h (by rcases b with b | b <;> simp [pad])
    have := (this _ _ hw).2; omega
lemma pad_trans {A : Finset (V ⊕ W)} {x y : V ⊕ W} (h : Relation.TransGen (On (pad W G) A) x y) :
    ∃ v w, x = .inl v ∧ y = .inl w ∧ Relation.TransGen (On G (univ.filter fun v => Sum.inl v ∈ A)) v w := by
  have one : ∀ x y, On (pad W G) A x y → ∃ v w, x = .inl v ∧ y = .inl w ∧ On G (univ.filter fun v => Sum.inl v ∈ A) v w := by
    rintro (v | v) (w | w) ⟨h1, h2, h3⟩
    · exact ⟨v, w, rfl, rfl, mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, h3⟩
    all_goals exact absurd h3 (by simp [pad])
  induction h with
  | single h => obtain ⟨v, w, h1, h2, h3⟩ := one _ _ h; exact ⟨v, w, h1, h2, Relation.TransGen.single h3⟩
  | tail _ h ih =>
    obtain ⟨v, w, h1, h2, h3⟩ := ih
    obtain ⟨v', w', h4, h5, h6⟩ := one _ _ h
    rw [h2] at h4; cases h4
    exact ⟨v, w', h1, h5, h3.tail h6⟩
lemma pad_trans' {A : Finset (V ⊕ W)} {v w : V} (h : Relation.TransGen (On G (univ.filter fun v => Sum.inl v ∈ A)) v w) : Relation.TransGen (On (pad W G) A) (.inl v) (.inl w) := by
  have one : ∀ a b, On G (univ.filter fun v => Sum.inl v ∈ A) a b → On (pad W G) A (.inl a) (.inl b) := fun a b h => ⟨(mem_filter.1 h.1).2, (mem_filter.1 h.2.1).2, h.2.2⟩
  induction h with
  | single h => exact Relation.TransGen.single (one _ _ h)
  | tail _ h ih => exact ih.tail (one _ _ h)
lemma pad_acyc {A : Finset (V ⊕ W)} : Acyc (pad W G) A ↔ Acyc G (univ.filter fun v => Sum.inl v ∈ A) := by
  constructor
  · intro h v hv; exact h _ (pad_trans' hv)
  · intro h x hx
    obtain ⟨v, w, rfl, h2, h3⟩ := pad_trans hx
    cases h2; exact h v h3
lemma pad_min {S : Finset V} (h : MinFVS G S) : MinFVS (pad W G) (S.image Sum.inl) := by
  constructor
  · unfold FVS; rw [pad_acyc]
    have e : (univ.filter fun v => (Sum.inl v : V ⊕ W) ∈ (S.image Sum.inl)ᶜ) = Sᶜ := by ext v; simp
    have h1 : Acyc G Sᶜ := h.1
    rw [← e] at h1; convert h1
  · intro S' h'
    have h1 : FVS G (univ.filter fun v => (Sum.inl v : V ⊕ W) ∈ S') := by
      unfold FVS at h' ⊢; rw [pad_acyc] at h'
      have e : (univ.filter fun v => (Sum.inl v : V ⊕ W) ∈ S')ᶜ = (univ.filter fun v => (Sum.inl v : V ⊕ W) ∈ S'ᶜ) := by ext v; simp
      rw [e]; convert h'
    refine card_image_le.trans ((h.2 _ h1).trans ?_)
    refine card_le_card_of_injOn Sum.inl (fun v hv => (mem_filter.1 hv).2) fun a _ b _ hab => Sum.inl.inj hab
lemma pad_cyc {S : Finset V} (h : ¬ Acyc G S) : ¬ Acyc (pad W G) (S.image Sum.inl) := by
  rw [pad_acyc]
  have : (univ.filter fun v => (Sum.inl v : V ⊕ W) ∈ S.image Sum.inl) = S := by ext v; simp
  rwa [this]
end pad
/-! ### Orders of growth -/
lemma box_card (d : ℕ) : (Box d).card = KK d ^ d := by unfold Box; rw [Fintype.card_piFinset]; simp
lemma Wd_le {d : ℕ} (hd : 0 < d) : Wd d ≤ KK d ^ (11*d) := by
  obtain ⟨K, hK⟩ : ∃ K, K = KK d := ⟨_, rfl⟩
  have K4 : 4 ≤ K := by
    rw [hK]; unfold KK DD BB LL; rw [Nat.add_sub_cancel]
    have h2 : 2 ≤ 16^(2*d) := by calc 2 ≤ 16^1 := by norm_num
                                  _ ≤ 16^(2*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 16^(2*d) ≤ (16^(2*d))^4 := Nat.le_self_pow (by norm_num) _
    have h4 : (16^(2*d))^4 ≤ ((16^(2*d))^4)^(16^(2*d)) := Nat.le_self_pow (by positivity) _
    omega
  have dK : d ≤ K := by rw [hK]; exact (lt_KK d).le
  have DK : DD d 1 ≤ K := by rw [hK]; unfold KK; omega
  have NK : Nw d ≤ K := by
    rw [hK]; unfold Nw; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    unfold KK DD BB LL; rw [Nat.add_sub_cancel]
    have h3 : 16^(2*d) ≤ (16^(2*d))^4 := Nat.le_self_pow (by norm_num) _
    have h4 : (16^(2*d))^4 ≤ ((16^(2*d))^4)^(16^(2*d)) := Nat.le_self_pow (by positivity) _
    omega
  have K1 : 1 ≤ K := by omega
  have eJ : Jt d ≤ K^(d+2) := by
    unfold Jt; rw [box_card, ← hK, show d+2 = d+1+1 by ring, pow_succ, pow_succ]; nlinarith [Nat.pos_of_ne_zero (show K^d*K ≠ 0 by positivity)]
  have t1 : DD d 1 * Hb d ≤ K^(d+6) := by
    unfold Hb Rg
    calc DD d 1 * (DD d 1 * (Jt d * Nw d * d)) ≤ K * (K * (K^(d+2) * K * K)) := by gcongr
      _ = K^(d+6) := by ring
  have t2 : (Jt d + 1) * (Box d).card ≤ K^(2*d+3) := by
    rw [box_card, ← hK]
    have : Jt d + 1 ≤ K^(d+3) := by
      have h0 : 0 < K^(d+2) := by positivity
      rw [show d+3 = d+2+1 by ring, pow_succ]; nlinarith
    calc (Jt d + 1) * K^d ≤ K^(d+3) * K^d := Nat.mul_le_mul_right _ this
      _ = K^(2*d+3) := by rw [← pow_add]; congr 1; ring
  have p1 : K^(d+6) ≤ K^(9*d) := Nat.pow_le_pow_right K1 (by omega)
  have p2 : K^(2*d+3) ≤ K^(9*d) := Nat.pow_le_pow_right K1 (by omega)
  have p3 : 1 ≤ K^(9*d) := Nat.one_le_pow _ _ K1
  unfold Wd; rw [← hK]
  calc d * (1 + DD d 1 * Hb d + (Jt d + 1) * (Box d).card) ≤ K * (K * K^(9*d)) := Nat.mul_le_mul dK (by nlinarith)
    _ = K^(9*d+2) := by ring
    _ ≤ K^(11*d) := Nat.pow_le_pow_right K1 (by omega)
lemma log_Wd {d : ℕ} (hd : 0 < d) : Real.log (Wd (d+1)) ≤ Real.exp (40 * d) := by
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd
  have W0 : 0 < Wd (d+1) := by unfold Wd; positivity
  have h1 : (Wd (d+1) : ℝ) ≤ (KK (d+1) : ℝ)^(11*(d+1)) := by exact_mod_cast Wd_le (Nat.succ_pos d)
  have h2 := Real.log_le_log (by exact_mod_cast W0) h1
  rw [Real.log_pow] at h2
  have h3 := loglog_KK hd
  have h4 : ((11*(d+1) : ℕ) : ℝ) ≤ Real.exp (22 * d) := by
    have := Real.add_one_le_exp (22*(d:ℝ)); push_cast; linarith
  have h5 : 0 ≤ Real.log (KK (d+1)) := Real.log_nonneg (by exact_mod_cast KK_pos)
  calc _ ≤ _ := h2
    _ ≤ Real.exp (22*d) * Real.exp (18*d) := mul_le_mul h4 h3 h5 (Real.exp_pos _).le
    _ = Real.exp (40*d) := by rw [← Real.exp_add]; congr 1; ring
lemma lt_Wd (d : ℕ) : d ≤ Wd d := by unfold Wd; exact Nat.le_mul_of_pos_right _ (by omega)
attribute [irreducible] Wd
lemma pick {n : ℕ} (h1 : (10:ℝ)^8 ≤ n) (h2 : (Wd 1)^4 ≤ n) : ∃ g d : ℕ, 1 ≤ d ∧ Wd d ≤ g ∧ 68 * (g:ℝ)^2 ≤ n * d ∧ (n:ℝ) * Real.log (Real.log n) ≤ 4000 * (g:ℝ)^2 := by
  have nr := h1
  have n0 : (0:ℝ) < n := by linarith
  -- the fourth root
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt (Real.sqrt n) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; exact Real.sqrt_nonneg _
  have y2 : y^2 = Real.sqrt n := by rw [hy]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have y4 : y^4 = n := by rw [show y^4 = (y^2)^2 by ring, y2]; exact Real.sq_sqrt n0.le
  have y100 : 100 ≤ y := by
    by_contra hc
    have : y^4 < 100^4 := pow_lt_pow_left₀ (not_le.1 hc) y0 (by norm_num)
    rw [y4] at this; norm_num at this nr; linarith
  have W1 : (Wd 1 : ℝ) ≤ y := by
    by_contra hc
    have : y^4 < (Wd 1 : ℝ)^4 := pow_lt_pow_left₀ (not_le.1 hc) y0 (by norm_num)
    have h3 : (Wd 1 : ℝ)^4 ≤ n := by exact_mod_cast h2
    rw [y4] at this; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (Real.log n) := ⟨_, rfl⟩
  have logn : 18 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le n0]
    calc Real.exp 18 = (Real.exp 1)^18 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286^18 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 18
      _ ≤ 10^8 := by norm_num
      _ ≤ n := nr
  have L1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
  -- the girth
  obtain ⟨z, hz⟩ : ∃ z, z = Real.sqrt (n * L) := ⟨_, rfl⟩
  have z2 : z^2 = n * L := by rw [hz]; exact Real.sq_sqrt (by positivity)
  have zy : y^2 ≤ z := by
    rw [y2, hz]; exact Real.sqrt_le_sqrt (by nlinarith)
  obtain ⟨g, hg⟩ : ∃ g, g = ⌊z/60⌋₊ := ⟨_, rfl⟩
  have g1 : (g:ℝ) ≤ z/60 := by rw [hg]; exact Nat.floor_le (by nlinarith)
  have g2 : z/60 < g + 1 := by rw [hg]; exact Nat.lt_floor_add_one _
  have gy : y ≤ g := by nlinarith
  -- the parameter
  have ex1 : Wd 1 ≤ g := by exact_mod_cast W1.trans gy
  have ltW : ∀ d, d ≤ Wd d := lt_Wd
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.findGreatest (fun d => Wd d ≤ g) g := ⟨_, rfl⟩
  have g0 : 1 ≤ g := (ltW 1).trans ex1
  have hd1 : 1 ≤ d := by rw [hd]; exact Nat.le_findGreatest g0 ex1
  have hdg : Wd d ≤ g := by rw [hd]; exact Nat.findGreatest_spec (P := fun d => Wd d ≤ g) (m := 1) g0 ex1
  have hdg2 : g < Wd (d+1) := by
    by_contra hc
    by_cases h : d+1 ≤ g
    · exact Nat.findGreatest_is_greatest (P := fun d => Wd d ≤ g) (n := g) (k := d+1) (by omega) h (not_lt.1 hc)
    · have := ltW (d+1); omega
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have Ld : L ≤ 42 * d := by
    have q1 : Real.log n = 4 * Real.log y := by rw [← y4, Real.log_pow]; norm_num
    have q2 : Real.log y ≤ Real.exp (40*d) := by
      refine le_trans (Real.log_le_log (by linarith) (gy.trans ?_)) (log_Wd hd1)
      exact_mod_cast hdg2.le
    have q3 : (4:ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    rw [hL, Real.log_le_iff_le_exp (by linarith), q1]
    calc 4 * Real.log y ≤ Real.exp 2 * Real.exp (40*d) := mul_le_mul q3 q2 (Real.log_nonneg (by linarith)) (Real.exp_pos _).le
      _ = Real.exp (2 + 40*d) := by rw [Real.exp_add]
      _ ≤ Real.exp (42*d) := Real.exp_le_exp.2 (by linarith)
  refine ⟨g, d, hd1, hdg, ?_, ?_⟩
  · have b5 : (g:ℝ)^2 ≤ n * L / 3600 := by
      calc (g:ℝ)^2 ≤ (z/60)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) g1 2
        _ = n * L / 3600 := by rw [div_pow, z2]; norm_num
    have b6 : (n:ℝ) * L ≤ n * (42*d) := mul_le_mul_of_nonneg_left Ld n0.le
    nlinarith
  · rw [← hL, ← z2]
    have : z ≤ 61 * g := by nlinarith
    nlinarith [this, pow_le_pow_left₀ (show 0 ≤ z by nlinarith) this 2]
lemma pad_all {V₀ : Type} [Fintype V₀] {G₀ : V₀ → V₀ → Prop} {S₀ : Finset V₀} {g n : ℕ} (cn : Fintype.card V₀ ≤ n) (a : GirthGe G₀ g) (b : MinFVS G₀ S₀) (c : ¬ Acyc G₀ S₀) :
    ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop) (S : Finset V), Fintype.card V = n ∧ GirthGe G g ∧ MinFVS G S ∧ ¬ Acyc G S := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V₀ + k = n := ⟨n - Fintype.card V₀, by omega⟩
  have a' := pad_girth (W := Fin k) a
  have b' := pad_min (W := Fin k) b
  have c' := pad_cyc (W := Fin k) c
  have e : Fintype.card (V₀ ⊕ Fin k) = n := by rw [Fintype.card_sum, Fintype.card_fin]; exact hk
  exact ⟨V₀ ⊕ Fin k, _, pad (Fin k) G₀, _, e, a', b', c'⟩
/-- **Lower bound.** For all large `n` there is a digraph on `n` vertices in which a least feedback vertex set contains a cycle and whose girth is
at least of order `√(n log log n)`. -/
theorem girth_lower {n : ℕ} (h1 : (10:ℝ)^8 ≤ n) (h2 : (Wd 1)^4 ≤ n) : ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop) (S : Finset V) (g : ℕ),
    Fintype.card V = n ∧ GirthGe G g ∧ MinFVS G S ∧ ¬ Acyc G S ∧ (n:ℝ) * Real.log (Real.log n) ≤ 4000 * (g:ℝ)^2 := by
  obtain ⟨g, d, hd1, hdg, p1, p2⟩ := pick h1 h2
  obtain ⟨Bn, b1, b2, b3⟩ := example_g hd1 hdg
  have cn : Fintype.card (GV d Bn) ≤ n := by
    have b4 : (Fintype.card (GV d Bn) : ℝ) * d ≤ 68 * (g:ℝ)^2 := by exact_mod_cast b3
    exact_mod_cast le_of_mul_le_mul_right (b4.trans p1) (by exact_mod_cast hd1)
  have gg : GirthGe (GA d Bn) g := fun v r hw hr => b2.trans (girth_L hd1 v r hw hr)
  obtain ⟨V, i, G, S, c1, c2, c3, c4⟩ := pad_all cn gg (min_L hd1 b1) (cyc_L hd1 b1)
  exact ⟨V, i, G, S, g, c1, c2, c3, c4, p2⟩
lemma upper_const {k : ℕ} (hk : 21 ≤ k) : 32 * Real.log (Nat.log 2 (k+1) + 2) ≤ 64 * Real.log (Real.log k) := by
  have kr : (21:ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (3:ℝ) ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h2 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    calc Real.exp 3 = (Real.exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286^3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 3
      _ ≤ 21 := by norm_num
      _ ≤ k := kr
  have h4 : (Nat.log 2 (k+1) : ℝ) * Real.log 2 ≤ Real.log k + 0.1 := by
    have e1 : (Nat.log 2 (k+1) : ℝ) * Real.log 2 ≤ Real.log ((k+1:ℕ):ℝ) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have e2 : Real.log ((k+1:ℕ):ℝ) = Real.log k + Real.log (1 + 1/k) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; push_cast; field_simp
    have e3 : Real.log (1 + 1/(k:ℝ)) ≤ 1/k := by have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1/k by positivity); linarith
    have e4 : (1:ℝ)/k ≤ 0.1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have h5 : (Nat.log 2 (k+1) : ℝ) + 2 ≤ (Real.log k)^2 := by
    have := Real.log_two_gt_d9
    have h0 : (0:ℝ) ≤ Nat.log 2 (k+1) := Nat.cast_nonneg _
    nlinarith
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_pow] at h6
  push_cast at h6; linarith
/-! ### Upper bounds -/
/-- The upper bound with natural logarithms. -/
theorem girth_upper' {V : Type*} [Fintype V] {G : V → V → Prop} (hn : 21 ≤ Fintype.card V) {g : ℕ} (hg : GirthGe G g) {S : Finset V} (hS : MinFVS G S) (hc : ¬ Acyc G S) :
    (g:ℝ)^2 ≤ 400 * (Fintype.card V * Real.log (Real.log (Fintype.card V))) := by
  have h1 := girth_upper hg hS hc
  have h2 := upper_const hn
  have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ Fintype.card V from Nat.cast_nonneg _)
  nlinarith
end CyclicFeedback
