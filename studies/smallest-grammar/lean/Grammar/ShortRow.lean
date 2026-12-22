import Grammar.Costs
import Grammar.GCover

/-! # Lemma 4.1 for covers with two pieces -/

open Classical Finset

namespace Grammar.Parts

variable {α : Type} {D : Data α}

/-- strings between two cuts inside the occurrences `[b, b+L)` of a finite list -/
def LI (D : Data α) (q : ℕ) (J : Finset (ℕ × ℕ)) : Set (List α) :=
  {w | ∃ x ∈ J, ∃ c c' : ℤ, Cut D q c ∧ Cut D q c' ∧ c < c' ∧ (x.1:ℤ) ≤ c ∧ c' ≤ x.1 + x.2 ∧ c' ≤ D.n ∧
    wd D c (c' - c).toNat = w}

/-- contiguous parts of a row -/
def Part (D : Data α) (q : ℕ) (x : ℤ) (l : ℕ) : Set (List α) :=
  {w | ∃ c c' : ℤ, Cut D q c ∧ Cut D q c' ∧ c < c' ∧ x ≤ c ∧ c' ≤ x + l ∧ wd D c (c' - c).toNat = w}

/-- `[x, u)` is written with `k` words, and fewer than `N` cuts lie strictly between `u` and `P` -/
structure Walk (D : Data α) (q : ℕ) (S : Set (List α)) (x y : ℤ) (u P : ℤ) (k N : ℕ) : Prop where
  xu : x ≤ u
  uy : u ≤ y
  cut : Cut D q u
  made : x = u ∨ Made S k (wd D x (u - x).toNat)
  few : (ccuts D q (u + 1) (P - 1)).card ≤ N

theorem Walk.mono {q : ℕ} {S S' : Set (List α)} {x y u P : ℤ} {k k' N N' : ℕ} (h : Walk D q S x y u P k N)
    (hS : S ⊆ S') (hk : k ≤ k') (hN : N ≤ N') : Walk D q S' x y u P k' N' :=
  ⟨h.xu, h.uy, h.cut, h.made.imp_right fun g => g.mono hS hk, h.few.trans hN⟩

theorem Walk.join {q : ℕ} {S : Set (List α)} {x y u P v : ℤ} {k N k' : ℕ} (h : Walk D q S x y u P k N)
    (huv : u ≤ v) (hv : u = v ∨ Made S k' (wd D u (v - u).toNat)) :
    x = v ∨ Made S (k + k') (wd D x (v - x).toNat) := by
  rcases h.made with h1 | h1 <;> rcases hv with h2 | h2
  · left; omega
  · right; rw [h1]; exact h2.mono subset_rfl (by omega)
  · right; rw [← h2]; exact h1.mono subset_rfl (by omega)
  · right; rw [wd_split h.xu huv]; exact h1.append h2

theorem mem_cc {q : ℕ} {a b z : ℤ} : z ∈ ccuts D q a b ↔ a ≤ z ∧ z ≤ b ∧ 0 ≤ z ∧ z ≤ D.n ∧ Cut D q z := by
  unfold ccuts; rw [mem_filter, mem_Icc, max_le_iff, le_min_iff]; tauto

theorem ccuts_union (q : ℕ) (a b c d : ℤ) (h : c ≤ b + 1) :
    (ccuts D q a d).card ≤ (ccuts D q a b).card + (ccuts D q c d).card := by
  refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
  obtain ⟨h1, h2, h3⟩ := mem_cc.1 hz
  by_cases h4 : z ≤ b
  · exact mem_union_left _ (mem_cc.2 ⟨h1, h4, h3⟩)
  · exact mem_union_right _ (mem_cc.2 ⟨by omega, h2, h3⟩)

theorem ccuts_mono (q : ℕ) {a b a' b' : ℤ} (h : a' ≤ a) (h' : b ≤ b') : ccuts D q a b ⊆ ccuts D q a' b' := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_cc.1 hz
  exact mem_cc.2 ⟨by omega, by omega, h3⟩

/-- the first cut from `t` on -/
theorem Walk.adv {q : ℕ} {S : Set (List α)} {x y u t : ℤ} {k N : ℕ} (h0 : 0 ≤ x) (hn : y ≤ D.n)
    (hy : Cut D q y) (hS : BW D q ⊆ S) (h : Walk D q S x y u t k N) (ht : t ≤ y) :
    ∃ v, t ≤ v ∧ u ≤ v ∧ v ≤ y ∧ Cut D q v ∧ (x = v ∨ Made S (k + (N + 1)) (wd D x (v - x).toNat)) ∧
      ∀ z, Cut D q z → t ≤ z → u ≤ z → v ≤ z := by
  let F := (ccuts D q (max t u) y)
  have hF : F.Nonempty := ⟨y, mem_cc.2 ⟨max_le ht h.uy, le_rfl, h0.trans (h.xu.trans h.uy), hn, hy⟩⟩
  have hv := F.min'_mem hF
  set v := F.min' hF
  obtain ⟨h1, h3, h5, h6, h2⟩ := mem_cc.1 hv
  have h7 := h.xu
  have h4 := max_le_iff.1 h1
  have least : ∀ z, Cut D q z → t ≤ z → u ≤ z → v ≤ z := by
    intro z z1 z2 z3
    by_cases hz : z ≤ y
    · exact F.min'_le z (mem_cc.2 ⟨max_le z2 z3, hz, by omega, by omega, z1⟩)
    · omega
  refine ⟨v, h4.1, h4.2, h3, h2, h.join h4.2 ?_, least⟩
  rcases eq_or_lt_of_le h4.2 with e | hlt
  · exact Or.inl e
  · right
    refine (row h.cut h2 hlt (h0.trans h.xu) (h3.trans hn)).mono hS (Nat.succ_le_succ ((card_le_card ?_).trans h.few))
    intro z hz
    obtain ⟨⟨z1, z2⟩, z3⟩ := mem_cuts.1 hz
    refine mem_cc.2 ⟨by omega, ?_, by omega, by omega, z3⟩
    by_contra hcon
    have := least z z3 (by omega) z1.le; omega

/-- a zone `[p, p']` in which the cuts are those of a listed occurrence -/
theorem Walk.zone {q : ℕ} {S : Set (List α)} {x y u p p' P : ℤ} {k N M : ℕ} (h0 : 0 ≤ x) (hn : y ≤ D.n)
    (hy : Cut D q y) (hS : BW D q ⊆ S) (h : Walk D q S x y u p k N) (hp : p ≤ p') (hp' : p' ≤ y)
    (hM : (ccuts D q (p' + 1) (P - 1)).card ≤ M) :
    ∃ Z : Finset (List α), Z.card ≤ 1 ∧ (∀ z ∈ Z, ∃ c c', Cut D q c ∧ Cut D q c' ∧ c < c' ∧ p ≤ c ∧ x ≤ c ∧
      c' ≤ p' ∧ wd D c (c' - c).toNat = z) ∧ ∃ v, Walk D q (S ∪ Z) x y v P (k + (N + 2)) M := by
  obtain ⟨v, v1, v2, v3, v4, v5, v6⟩ := h.adv h0 hn hy hS (hp.trans hp')
  have hxv : x ≤ v := h.xu.trans v2
  by_cases hv : v ≤ p'
  swap
  · exact ⟨∅, by simp, by simp, v, hxv, v3, v4, v5.imp_right fun g => g.mono Set.subset_union_left (by omega),
      (card_le_card (ccuts_mono q (by omega) le_rfl)).trans hM⟩
  let F := ccuts D q v p'
  have hF : F.Nonempty := ⟨v, mem_cc.2 ⟨le_rfl, hv, by omega, by omega, v4⟩⟩
  have hw := F.max'_mem hF
  set w := F.max' hF
  obtain ⟨w1, w3, -, -, w2⟩ := mem_cc.1 hw
  refine ⟨if v < w then {wd D v (w - v).toNat} else ∅, by split_ifs <;> simp, fun z hz => ?_,
    w, by omega, by omega, w2, ?_, (card_le_card fun z hz => ?_).trans hM⟩
  · split_ifs at hz with hlt
    · rw [mem_singleton] at hz; exact ⟨v, w, v4, w2, hlt, v1, hxv, w3, hz.symm⟩
    · simp at hz
  · rcases eq_or_lt_of_le w1 with e | hlt
    · rw [← e]; exact v5.imp_right fun g => g.mono Set.subset_union_left (by omega)
    · right
      rw [if_pos hlt]
      have h1 : Made (S ∪ (({wd D v (w - v).toNat} : Finset (List α)) : Set (List α))) 1 (wd D v (w - v).toNat) :=
        Made.one (Or.inr (by simp))
      rcases v5 with v5 | v5
      · rw [v5]; exact h1.mono subset_rfl (by omega)
      · rw [wd_split hxv w1]; exact ((v5.mono Set.subset_union_left le_rfl).append h1).mono subset_rfl (by omega)
  · obtain ⟨z1, z3, z4⟩ := mem_cc.1 hz
    refine mem_cc.2 ⟨?_, z3, z4⟩
    by_contra hcon
    have := F.le_max' z (mem_cc.2 ⟨by omega, by omega, z4⟩)
    omega

/-- no zone -/
theorem Walk.skip {q : ℕ} {S : Set (List α)} {x y u P P' : ℤ} {k N M : ℕ} (h : Walk D q S x y u P k N)
    (hM : (ccuts D q P (P' - 1)).card ≤ M) : Walk D q S x y u P' k (N + M) :=
  ⟨h.xu, h.uy, h.cut, h.made, (ccuts_union q _ _ _ _ (by omega)).trans (Nat.add_le_add h.few hM)⟩

/-- density for the walks -/
theorem ccuts_few (hD : Scaled D) (q : ℕ) {a b : ℤ} {N : ℕ} (h : (b - a : ℤ) ≤ (N:ℝ) * ((3:ℝ) / 2) ^ (q / 2)) :
    (ccuts D q a b).card ≤ 14 + 12 * N := by
  by_cases hab : a ≤ b
  swap
  · rw [eq_empty_of_forall_notMem (s := ccuts D q a b) fun z hz => by have := mem_cc.1 hz; omega]; simp
  have h1 := ccuts_card hD q hab
  have hs : (0:ℝ) < ((3:ℝ) / 2) ^ (q / 2) := by positivity
  have h2 : ((b - a : ℤ) : ℝ) / ((3:ℝ) / 2) ^ (q / 2) ≤ N := by rwa [div_le_iff₀ hs]
  have h3 : ((ccuts D q a b).card : ℝ) ≤ ((14 + 12 * N : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h3

/-- one piece of a cover -/
theorem Walk.piece (hD : Scaled D) {T : List α} (hT : Text D T) {q s : ℕ} {I : Finset (List α)}
    {occ : List α → ℕ} (hocc : ∀ w ∈ I, occ w + w.length ≤ T.length ∧ sub T (occ w) w.length = w)
    (hs : (s:ℝ) ≤ 2 * ((3:ℝ) / 2) ^ (q / 2)) {x : ℤ} {l : ℕ} (h0 : 0 ≤ x) (hn : x + l ≤ D.n)
    (hy : Cut D q (x + l)) {S : Set (List α)} (hS : BW D q ⊆ S) {u P : ℤ} {k N L : ℕ}
    (h : Walk D q S x (x + l) u P k N) (hP : x ≤ P) (hPL : P + L ≤ x + l) (hpc : Pc I s (wd D P L)) :
    ∃ Z : Finset (List α), Z.card ≤ 1 ∧ (∀ z ∈ Z, z ∈ LI D q (I.image fun w => (occ w, w.length)) ∧ z ∈ Part D q x l) ∧
      ∃ v, Walk D q (S ∪ Z) x (x + l) v (P + L) (k + N + 160) (N + 320) := by
  have hσ : (1:ℝ) ≤ ((3:ℝ) / 2) ^ (q / 2) := one_le_pow₀ (by norm_num)
  set σ := ((3:ℝ) / 2) ^ (q / 2) with hσd
  have hr := r_le hD q
  rw [← hσd] at hr
  set ρ := r D q with hρ
  obtain ⟨y₁, z, y₂, e, l1, l2, hz⟩ := hpc
  have eL : L = y₁.length + z.length + y₂.length := by
    have := congrArg List.length e; simpa [add_assoc] using this
  have b1 : (y₁.length : ℝ) ≤ 2 * σ := le_trans (by exact_mod_cast l1.le) hs
  have b2 : (y₂.length : ℝ) ≤ 2 * σ := le_trans (by exact_mod_cast l2.le) hs
  by_cases hzone : z ≠ [] ∧ P + y₁.length + ρ ≤ P + L - y₂.length - ρ
  swap
  · have hsm : (z.length : ℝ) ≤ 2 * ρ := by
      by_cases h1 : z = []
      · rw [h1]; simp
      · have : ¬ (P + y₁.length + ρ ≤ P + L - y₂.length - ρ) := fun h2 => hzone ⟨h1, h2⟩
        exact_mod_cast (by omega : z.length ≤ 2 * ρ)
    refine ⟨∅, by simp, by simp, u, ?_⟩
    refine (h.skip (M := 302) (P' := P + L) ((ccuts_few hD q (N := 24) ?_).trans (by norm_num))).mono
      Set.subset_union_left (by omega) (by omega)
    have : (L:ℝ) = y₁.length + z.length + y₂.length := by exact_mod_cast eL
    push_cast; rw [← hσd]; linarith
  · obtain ⟨hz0, hpp⟩ := hzone
    have w1 : Walk D q S x (x + l) u (P + y₁.length + ρ) k (N + 158) :=
      h.skip ((ccuts_few hD q (N := 12) (by push_cast; rw [← hσd]; linarith)).trans (by norm_num))
    obtain ⟨Z, z1, z2, v, z3⟩ := w1.zone (p' := P + L - y₂.length - ρ) (P := P + L) (M := 158) h0 hn hy hS hpp
      (by omega) ((ccuts_few hD q (N := 12) (by push_cast; rw [← hσd]; linarith)).trans (by norm_num))
    refine ⟨Z, z1, fun w hw => ?_, v, z3.mono subset_rfl (by omega) (by omega)⟩
    obtain ⟨c, c', c1, c2, c3, c4, c5, c6, rfl⟩ := z2 w hw
    refine ⟨?_, c, c', c1, c2, c3, c5, by omega, rfl⟩
    obtain ⟨x₀, hx₀, hzx⟩ := hz.resolve_left hz0
    obtain ⟨o1, o2⟩ := hocc x₀ hx₀
    obtain ⟨i, i1, i2⟩ := infix_pos hzx
    -- the text at the two places
    have t1 : z = wd D (P + y₁.length) z.length := by
      rw [eL, wd_add, wd_add] at e
      have := List.append_inj_left e (by simp)
      exact (List.append_inj_right this (by simp)).symm
    have t2 : z = wd D ((occ x₀ + i : ℕ) : ℤ) z.length := by
      have h3 : sub T (occ x₀ + i) z.length = z := by
        rw [← sub_sub T (k := x₀.length) i1, o2, i2]
      rw [hT.sub (by omega)] at h3
      exact h3.symm
    have hTn := hT.1
    have ht : ∀ w, P + y₁.length ≤ w → w < P + y₁.length + z.length →
        D.t w = D.t (w + ((occ x₀ + i : ℕ) - (P + y₁.length))) := by
      intro w w1 w2
      have h3 := congrArg (fun a => a[(w - (P + y₁.length)).toNat]?) (t1.symm.trans t2)
      have hw' : (w - (P + y₁.length)).toNat < z.length := by omega
      simp only [wd, List.getElem?_map, List.getElem?_range hw', Option.map_some, Option.some.injEq] at h3
      rw [show P + (y₁.length : ℤ) + ((w - (P + y₁.length)).toNat : ℤ) = w by omega,
        show ((occ x₀ + i : ℕ) : ℤ) + ((w - (P + y₁.length)).toNat : ℤ) =
          w + ((occ x₀ + i : ℕ) - (P + y₁.length)) by omega] at h3
      exact h3
    have g := local_ (D := D) (a := P + y₁.length) (b := P + y₁.length + z.length)
      (d := (occ x₀ + i : ℕ) - (P + y₁.length)) (by omega) (by omega) (by omega) (by omega) ht q
    rw [← hρ] at g
    refine ⟨_, mem_image_of_mem _ hx₀, c + ((occ x₀ + i : ℕ) - (P + y₁.length)),
      c' + ((occ x₀ + i : ℕ) - (P + y₁.length)), ?_, ?_, by omega, by simp only; omega, by simp only; omega,
      by omega, ?_⟩
    · unfold Cut at c1 ⊢; rw [← g.2 c (by omega) (by omega)]; exact c1
    · unfold Cut at c2 ⊢; rw [← g.2 c' (by omega) (by omega)]; exact c2
    · rw [show c' + ((occ x₀ + i : ℕ) - (P + y₁.length)) - (c + ((occ x₀ + i : ℕ) - (P + y₁.length))) = c' - c by ring]
      refine wd_congr fun k hk => ?_
      rw [ht (c + k) (by omega) (by omega)]
      congr 1; ring

/-- Lemma 4.1: a short row consists of at most two listed parts of itself and a bounded number of
fine blocks -/
theorem short_row2 (hD : Scaled D) {T : List α} (hT : Text D T) {q s m : ℕ} {I : Finset (List α)}
    (hI : Covers T s m I) {occ : List α → ℕ}
    (hocc : ∀ w ∈ I, occ w + w.length ≤ T.length ∧ sub T (occ w) w.length = w)
    (hs : (s:ℝ) ≤ 2 * ((3:ℝ) / 2) ^ (q / 2)) {x : ℤ} {l : ℕ} (hl : 0 < l) (h0 : 0 ≤ x) (hn : x + l ≤ D.n)
    (hx : Cut D q x) (hy : Cut D q (x + l)) (hm : l ≤ m) :
    ∃ Z : Finset (List α), Z.card ≤ 2 ∧
      (∀ z ∈ Z, z ∈ LI D q (I.image fun w => (occ w, w.length)) ∧ z ∈ Part D q x l) ∧
      Made (BW D q ∪ Z) 1300 (wd D x l) := by
  have hTn := hT.1
  have e0 : wd D x l = sub T x.toNat l := by
    rw [hT.sub (by omega)]; unfold wd
    exact List.map_congr_left fun i _ => by rw [show ((x.toNat : ℕ) : ℤ) = x by omega]
  obtain ⟨y₁, y₂, e, p1, p2⟩ := hI.2 (wd D x l) (by rw [e0]; exact sub_infix _ _ _) (by simpa using hm)
  have eL : l = y₁.length + y₂.length := by simpa using congrArg List.length e
  rw [eL, wd_add] at e
  have t1 : wd D x y₁.length = y₁ := List.append_inj_left e (by simp)
  have t2 : wd D (x + y₁.length) y₂.length = y₂ := List.append_inj_right e (by simp)
  rw [← t1] at p1
  rw [← t2] at p2
  have w0 : Walk D q (BW D q) x (x + l) x x 0 0 :=
    ⟨le_rfl, by omega, hx, Or.inl rfl, by
      rw [eq_empty_of_forall_notMem (s := ccuts D q (x + 1) (x - 1)) fun z hz => by have := mem_cc.1 hz; omega]; simp⟩
  obtain ⟨Z, z1, z2, v, z3⟩ := w0.piece hD hT hocc hs h0 hn hy subset_rfl le_rfl (by omega) p1
  obtain ⟨Z', z1', z2', v', z3'⟩ := z3.piece hD hT hocc hs h0 hn hy Set.subset_union_left (by omega) (by omega) p2
  obtain ⟨a, a1, -, a3, -, a5, -⟩ := z3'.adv h0 hn hy (Set.subset_union_left.trans Set.subset_union_left) (by omega)
  have ha : a = x + l := by omega
  subst ha
  refine ⟨Z ∪ Z', (card_union_le _ _).trans (by omega), fun z hz => ?_, ?_⟩
  · rcases mem_union.1 hz with h | h
    exacts [z2 z h, z2' z h]
  · rcases a5 with h | h
    · omega
    · rw [show (x + (l:ℤ) - x).toNat = l by omega] at h
      refine h.mono ?_ (by norm_num)
      rw [coe_union, Set.union_assoc]

end Grammar.Parts
