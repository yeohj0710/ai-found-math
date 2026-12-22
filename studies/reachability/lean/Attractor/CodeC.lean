import Mathlib
import Attractor.Select
import Attractor.Tree

/-! # Section 3: joins at centers, as a bit string, and one decoding step (Proposition 3.3) -/

open Finset

namespace Attractor

/-! ### Ranks and binary digits -/

section Rank

variable {β γ : Type} [LinearOrder γ]

/-- rank of `x` in `s`, ordered by `f` -/
def rk (f : β → γ) (s : Finset β) (x : β) : ℕ := (s.filter fun y => f y < f x).card

theorem rk_lt_card {f : β → γ} {s : Finset β} {x : β} (hx : x ∈ s) : rk f s x < s.card :=
  card_lt_card ⟨filter_subset _ _, fun h => lt_irrefl _ (mem_filter.1 (h hx)).2⟩

theorem rk_lt_rk {f : β → γ} {s : Finset β} {x y : β} (hx : x ∈ s) (h : f x < f y) :
    rk f s x < rk f s y := by
  refine card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨h1, h2.trans h⟩
  · exact lt_irrefl _ (mem_filter.1 (hsub (mem_filter.2 ⟨hx, h⟩))).2

theorem rk_inj {f : β → γ} (hf : Function.Injective f) {s : Finset β} {x y : β} (hx : x ∈ s)
    (hy : y ∈ s) (h : rk f s x = rk f s y) : x = y := by
  rcases lt_trichotomy (f x) (f y) with h1 | h1 | h1
  · exact absurd h (rk_lt_rk hx h1).ne
  · exact hf h1
  · exact absurd h (rk_lt_rk hy h1).ne'

end Rank

/-- the path of the cell `(x, y)` in a quadtree of height `r` -/
def dig (r x y : ℕ) : Fin r → Fin 4 := fun i =>
  ⟨2 * (x / 2 ^ (r - 1 - i) % 2) + y / 2 ^ (r - 1 - i) % 2, by omega⟩

theorem eq_of_bits {r x y : ℕ} (hx : x < 2 ^ r) (hy : y < 2 ^ r)
    (h : ∀ t < r, x / 2 ^ t % 2 = y / 2 ^ t % 2) : x = y := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases ht : t < r
  · rw [h t ht]
  · have h2 : 2 ^ r ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (hx.trans_le h2), Nat.div_eq_of_lt (hy.trans_le h2)]

theorem dig_inj {r x y x' y' : ℕ} (hx : x < 2 ^ r) (hy : y < 2 ^ r) (hx' : x' < 2 ^ r)
    (hy' : y' < 2 ^ r) (h : dig r x y = dig r x' y') : x = x' ∧ y = y' := by
  have key : ∀ t < r, x / 2 ^ t % 2 = x' / 2 ^ t % 2 ∧ y / 2 ^ t % 2 = y' / 2 ^ t % 2 := by
    intro t ht
    have h1 := congrArg Fin.val (congrFun h ⟨r - 1 - t, by omega⟩)
    simp only [dig] at h1
    rw [show r - 1 - (r - 1 - t) = t by omega] at h1
    omega
  exact ⟨eq_of_bits hx hx' fun t ht => (key t ht).1, eq_of_bits hy hy' fun t ht => (key t ht).2⟩

/-- several trees one after another can be read back -/
theorem flat_parse {ι : Type} {c : ℕ} (r : ι → ℕ) (D D' : (g : ι) → Finset (Fin (r g) → Fin c)) :
    ∀ (l : List ι) (s s' : List Bool), (∀ g ∈ l, (D g).Nonempty) → (∀ g ∈ l, (D' g).Nonempty) →
      (l.flatMap fun g => enc (r g) (D g)) ++ s = (l.flatMap fun g => enc (r g) (D' g)) ++ s' →
      (∀ g ∈ l, D g = D' g) ∧ s = s' := by
  intro l
  induction l with
  | nil => intro s s' _ _ h; exact ⟨by simp, by simpa using h⟩
  | cons g l ih =>
    intro s s' h1 h2 h
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨a, b⟩ := enc_parse _ _ _ _ _ (h1 g (by simp)) (h2 g (by simp)) h
    obtain ⟨c, d⟩ := ih s s' (fun g hg => h1 g (by simp [hg])) (fun g hg => h2 g (by simp [hg])) b
    exact ⟨fun g' hg' => (List.mem_cons.1 hg').elim (fun e => e ▸ a) (c g'), d⟩

/-! ### The code of one step -/

open scoped Classical

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α] {K : ℕ}

/-- the cores of centers -/
noncomputable def cores (σ : Equiv.Perm (Key K α)) (T : ℤ → α) (u : ℕ) : Finset (List α) :=
  (allWords α (8 * u)).filter fun U => ∃ j, Cent σ T u j ∧ W T (j - 4 * u) (8 * u) = U

/-- left contexts of a core -/
noncomputable def LL (T : ℤ → α) (u m : ℕ) (U : List α) : Finset (List α) :=
  (allWords α (m - 8 * u)).filter fun L => L ++ U ∈ S T m

/-- right contexts of a core -/
noncomputable def RR (T : ℤ → α) (u m : ℕ) (U : List α) : Finset (List α) :=
  (allWords α (m - 8 * u)).filter fun R => U ++ R ∈ S T m

/-- the relation `E_U` -/
noncomputable def Rel (T : ℤ → α) (u m : ℕ) (U : List α) : Finset (List α × List α) :=
  (LL T u m U ×ˢ RR T u m U).filter fun q => q.1 ++ U ++ q.2 ∈ S T (2 * m - 8 * u)

/-- left contexts are ordered by the reversed words -/
noncomputable def rkL (T : ℤ → α) (u m : ℕ) (U L : List α) : ℕ := rk List.reverse (LL T u m U) L

noncomputable def rkR (T : ℤ → α) (u m : ℕ) (U R : List α) : ℕ := rk id (RR T u m U) R

/-- height of the quadtree of a core -/
noncomputable def lev (T : ℤ → α) (u m : ℕ) (U : List α) : ℕ :=
  Nat.clog 2 (max (LL T u m U).card (RR T u m U).card)

/-- the relation as a set of paths of length `r` -/
noncomputable def Dg (T : ℤ → α) (u m : ℕ) (U : List α) (r : ℕ) : Finset (Fin r → Fin 4) :=
  (Rel T u m U).image fun q => dig r (rkL T u m U q.1) (rkR T u m U q.2)

noncomputable def codeC (σ : Equiv.Perm (Key K α)) (T : ℤ → α) (u m : ℕ) : List Bool :=
  (cores σ T u).toList.flatMap fun U => enc (lev T u m U) (Dg T u m U (lev T u m U))

theorem mem_LL {T : ℤ → α} {u m : ℕ} (hm : 8 * u ≤ m) {U L : List α} (hU : U.length = 8 * u) :
    L ∈ LL T u m U ↔ ∃ a, W T a (m - 8 * u) = L ∧ W T (a + (m - 8 * u : ℕ)) (8 * u) = U := by
  unfold LL
  rw [mem_filter, mem_allWords]
  constructor
  · rintro ⟨h1, a, h2⟩
    have h3 : W T a m = W T a (m - 8 * u) ++ W T (a + (m - 8 * u : ℕ)) (8 * u) := by
      rw [← W_add]; congr 1; omega
    simp only at h2
    rw [h3] at h2
    obtain ⟨p, q⟩ := List.append_inj h2 (by simp [h1])
    exact ⟨a, p, q⟩
  · rintro ⟨a, rfl, rfl⟩
    refine ⟨by simp, a, ?_⟩
    simp only
    rw [← W_add]; congr 1; omega

theorem mem_RR {T : ℤ → α} {u m : ℕ} (hm : 8 * u ≤ m) {U R : List α} (hU : U.length = 8 * u) :
    R ∈ RR T u m U ↔ ∃ a, W T a (8 * u) = U ∧ W T (a + (8 * u : ℕ)) (m - 8 * u) = R := by
  unfold RR
  rw [mem_filter, mem_allWords]
  constructor
  · rintro ⟨h1, a, h2⟩
    have h3 : W T a m = W T a (8 * u) ++ W T (a + (8 * u : ℕ)) (m - 8 * u) := by
      rw [← W_add]; congr 1; omega
    simp only at h2
    rw [h3] at h2
    obtain ⟨p, q⟩ := List.append_inj h2 (by simp [hU])
    exact ⟨a, p, q⟩
  · rintro ⟨a, rfl, rfl⟩
    refine ⟨by simp, a, ?_⟩
    simp only
    rw [← W_add]; congr 1; omega

/-- the long word around a position, split at the core -/
theorem W_split {T : ℤ → α} {u m : ℕ} (hm : 8 * u ≤ m) (j : ℤ) :
    W T (j - m + 4 * u) (2 * m - 8 * u) =
      W T (j - m + 4 * u) (m - 8 * u) ++ W T (j - 4 * u) (8 * u) ++ W T (j + 4 * u) (m - 8 * u) := by
  have e1 : j - m + 4 * u + ((m - 8 * u : ℕ) : ℤ) = j - 4 * u := by omega
  have e2 : j - m + 4 * u + ((m - 8 * u + 8 * u : ℕ) : ℤ) = j + 4 * u := by omega
  rw [show 2 * m - 8 * u = (m - 8 * u) + 8 * u + (m - 8 * u) by omega, W_add, W_add, e1, e2]

/-- the pair of contexts of any position belongs to the relation of its core -/
theorem rel_mem {T : ℤ → α} {u m : ℕ} (hm : 8 * u ≤ m) (j : ℤ) :
    (W T (j - m + 4 * u) (m - 8 * u), W T (j + 4 * u) (m - 8 * u)) ∈
      Rel T u m (W T (j - 4 * u) (8 * u)) := by
  unfold Rel
  refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_LL hm (by simp)).2 ⟨_, rfl, ?_⟩
    congr 1; omega
  · refine (mem_RR hm (by simp)).2 ⟨j - 4 * u, rfl, ?_⟩
    simp only
    congr 1; push_cast; omega
  · exact ⟨j - m + 4 * u, W_split hm j⟩

theorem cores_subset {σ : Equiv.Perm (Key K α)} {T T' : ℤ → α} {u m : ℕ} (hu : 0 < u)
    (hK : 4 * u ≤ K) (hm : 8 * u ≤ m) (hS : S T m = S T' m) : cores σ T u ⊆ cores σ T' u := by
  intro U hU
  obtain ⟨h1, j, hj, rfl⟩ := mem_filter.1 hU
  refine mem_filter.2 ⟨h1, ?_⟩
  have h8 : W T (j - 4 * u) (8 * u) ∈ S T' (8 * u) := S_mono hm hS ▸ ⟨j - 4 * u, rfl⟩
  obtain ⟨a, ha⟩ := h8
  simp only at ha
  have hd := W_eq_iff_int.1 ha.symm
  refine ⟨j + (a - (j - 4 * u)), Cent.congr σ hu hK (fun x h1 h2 => hd x (by omega) ?_) hj, ?_⟩
  · push_cast; omega
  · rw [← ha]; congr 1; omega

theorem LL_congr {T T' : ℤ → α} {u m : ℕ} (hS : S T m = S T' m) (U : List α) :
    LL T u m U = LL T' u m U := by unfold LL; rw [hS]

theorem RR_congr {T T' : ℤ → α} {u m : ℕ} (hS : S T m = S T' m) (U : List α) :
    RR T u m U = RR T' u m U := by unfold RR; rw [hS]

theorem rkL_lt {T : ℤ → α} {u m : ℕ} {U L : List α} (h : L ∈ LL T u m U) :
    rkL T u m U L < 2 ^ lev T u m U :=
  (rk_lt_card h).trans_le ((le_max_left _ _).trans (Nat.le_pow_clog (by norm_num) _))

theorem rkR_lt {T : ℤ → α} {u m : ℕ} {U R : List α} (h : R ∈ RR T u m U) :
    rkR T u m U R < 2 ^ lev T u m U :=
  (rk_lt_card h).trans_le ((le_max_right _ _).trans (Nat.le_pow_clog (by norm_num) _))

theorem Dg_nonempty {σ : Equiv.Perm (Key K α)} {T : ℤ → α} {u m : ℕ} (hm : 8 * u ≤ m) {U : List α}
    (hU : U ∈ cores σ T u) (r : ℕ) : (Dg T u m U r).Nonempty := by
  obtain ⟨-, j, -, rfl⟩ := mem_filter.1 hU
  exact ⟨_, mem_image_of_mem _ (rel_mem hm j)⟩

/-- equal digit sets and equal lists give equal relations -/
theorem Rel_of_Dg {T T' : ℤ → α} {u m : ℕ} (hS : S T m = S T' m) {U : List α}
    (h : Dg T u m U (lev T u m U) = Dg T' u m U (lev T u m U))
    {q : List α × List α} (hq : q ∈ Rel T u m U) : q ∈ Rel T' u m U := by
  have e1 : ∀ L, rkL T' u m U L = rkL T u m U L := fun L => by unfold rkL; rw [LL_congr hS]
  have e2 : ∀ R, rkR T' u m U R = rkR T u m U R := fun R => by unfold rkR; rw [RR_congr hS]
  have h4 := mem_image_of_mem (fun q : List α × List α =>
    dig (lev T u m U) (rkL T u m U q.1) (rkR T u m U q.2)) hq
  change _ ∈ Dg T u m U (lev T u m U) at h4
  rw [h] at h4
  obtain ⟨q', hq', h5⟩ := mem_image.1 h4
  obtain ⟨p1, p2⟩ := mem_product.1 (mem_filter.1 hq).1
  obtain ⟨p1', p2'⟩ := mem_product.1 (mem_filter.1 hq').1
  have p1'' : q'.1 ∈ LL T u m U := by rw [LL_congr hS]; exact p1'
  have p2'' : q'.2 ∈ RR T u m U := by rw [RR_congr hS]; exact p2'
  simp only [e1, e2] at h5
  obtain ⟨a, b⟩ := dig_inj (rkL_lt p1'') (rkR_lt p2'') (rkL_lt p1) (rkR_lt p2) h5
  have a' := rk_inj List.reverse_injective p1'' p1 a
  have b' := rk_inj Function.injective_id p2'' p2 b
  have hqq : q' = q := Prod.ext a' b'
  rw [← hqq]
  exact hq'

/-- the code of a step can be read by a reader who knows `S_m`, and gives all words at centers -/
theorem codeC_parse {σ : Equiv.Perm (Key K α)} {T T' : ℤ → α} {u m : ℕ} (hu : 0 < u)
    (hK : 4 * u ≤ K) (hm : 8 * u ≤ m) (hS : S T m = S T' m) {s s' : List Bool}
    (h : codeC σ T u m ++ s = codeC σ T' u m ++ s') :
    s = s' ∧ cores σ T u = cores σ T' u ∧ (∀ U ∈ cores σ T u, Rel T u m U = Rel T' u m U) := by
  have hc : cores σ T u = cores σ T' u :=
    Subset.antisymm (cores_subset hu hK hm hS) (cores_subset hu hK hm hS.symm)
  have hlev : ∀ U, lev T' u m U = lev T u m U := fun U => by
    unfold lev; rw [LL_congr hS, RR_congr hS]
  unfold codeC at h
  rw [← hc] at h
  have henc : ∀ U, enc (lev T' u m U) (Dg T' u m U (lev T' u m U)) =
      enc (lev T u m U) (Dg T' u m U (lev T u m U)) := fun U => by rw [hlev]
  simp only [henc] at h
  obtain ⟨p, q⟩ := flat_parse _ (fun U => Dg T u m U (lev T u m U))
    (fun U => Dg T' u m U (lev T u m U)) _ s s'
    (fun U hU => Dg_nonempty hm (mem_toList.1 hU) _)
    (fun U hU => Dg_nonempty hm (hc ▸ mem_toList.1 hU : U ∈ cores σ T' u) _) h
  refine ⟨q, hc, fun U hU => ?_⟩
  have h1 := p U (mem_toList.2 hU)
  ext x
  refine ⟨Rel_of_Dg hS h1, Rel_of_Dg hS.symm ?_⟩
  rw [hlev]
  exact h1.symm

/-- Proposition 3.3: `S_m`, the words at centers and the windows of the second kind give `S_(m+6u)` -/
theorem step_subset {σ : Equiv.Perm (Key K α)} {T T' : ℤ → α} {u m : ℕ} (hu : 0 < u)
    (hm : 24 * u ≤ m)
    (hrel : ∀ U ∈ cores σ T u, Rel T u m U = Rel T' u m U)
    (hrun : ∀ a, RunWindow T u m a → W T a (m + 6 * u) ∈ S T' (m + 6 * u)) :
    S T (m + 6 * u) ⊆ S T' (m + 6 * u) := by
  rintro _ ⟨a, rfl⟩
  by_cases hcen : ∃ j, a + 10 * u ≤ j ∧ j ≤ a + m - 4 * u ∧ Cent σ T u j
  · obtain ⟨j, h1, h2, hj⟩ := hcen
    have hU : W T (j - 4 * u) (8 * u) ∈ cores σ T u :=
      mem_filter.2 ⟨mem_allWords.2 (by simp), j, hj, rfl⟩
    have h3 := rel_mem (T := T) (u := u) (m := m) (by omega) j
    rw [hrel _ hU] at h3
    obtain ⟨c, hc⟩ := (mem_filter.1 h3).2
    simp only at hc
    rw [← W_split (by omega) j] at hc
    refine ⟨a + (c - (j - m + 4 * u)), (W_sub hc.symm a _ (by omega) ?_).symm⟩
    push_cast
    omega
  · push Not at hcen
    exact hrun a (cover σ hu hm a fun j h1 h2 h3 => hcen j h1 h2 h3)

end Attractor
