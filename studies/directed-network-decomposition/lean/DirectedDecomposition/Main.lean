import DirectedDecomposition.Rounds

/-! Consequences: girth, lower bounds (sections 1 and 8). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

/-- a directed cycle of length `n` given by distinct vertices `c 0, …, c (n-1)` -/
def IsCycle {V : Type*} (G : V → V → Prop) (n : ℕ) (c : ZMod n → V) : Prop :=
  0 < n ∧ Function.Injective c ∧ ∀ i, G (c i) (c (i + 1))

lemma shortest {V : Type*} {G : V → V → Prop} {S : Set V} : ∀ n : ℕ, ∀ c : ℕ → V, 0 < n → (∀ i ≤ n, c i ∈ S) → (∀ i < n, G (c i) (c (i+1))) → c n = c 0 →
    ∃ m ≤ n, ∃ d : ZMod m → V, IsCycle G m d ∧ ∀ i, d i ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hn hS hc heq
    by_cases hinj : ∀ i < n, ∀ j < n, c i = c j → i = j
    · haveI : NeZero n := ⟨hn.ne'⟩
      refine ⟨n, le_refl _, fun i => c i.val, ⟨hn, ?_, ?_⟩, fun i => hS _ (ZMod.val_lt i).le⟩
      · intro i j h; exact ZMod.val_injective n (hinj _ (ZMod.val_lt i) _ (ZMod.val_lt j) h)
      · intro i
        have h1 := hc i.val (ZMod.val_lt i)
        have h2 : c (i + 1).val = c (i.val + 1) := by
          rw [ZMod.val_add]
          rcases Nat.lt_or_ge (i.val + 1) n with h | h
          · have : (1 : ZMod n).val = 1 := by
              rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
            rw [this, Nat.mod_eq_of_lt h]
          · have h3 : i.val + 1 = n := by have := ZMod.val_lt i; omega
            rw [h3, heq, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, h3, Nat.mod_self]
        show G (c i.val) (c (i+1).val)
        rw [h2]; exact h1
    · simp only [not_forall] at hinj
      obtain ⟨i, hi, j, hj, hij, hne⟩ := hinj
      wlog hlt : i < j generalizing i j
      · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
      obtain ⟨m, hm, d, hd⟩ := ih (j - i) (by omega) (fun k => c (i + k)) (by omega) (fun k hk => hS _ (by omega))
        (fun k hk => hc (i+k) (by omega)) (by simp only [Nat.add_zero]; rw [Nat.add_sub_cancel' hlt.le]; exact hij.symm)
      exact ⟨m, by omega, d, hd⟩


/-- `G` can be coloured with `k` colours so that no directed cycle has one colour (dichromatic number at most `k`) -/
def Colourable {V : Type*} (G : V → V → Prop) (k : ℕ) : Prop :=
  ∃ col : V → Fin k, ∀ (n : ℕ) (c : ZMod n → V), IsCycle G n c → ¬ ∃ b, ∀ i, col (c i) = b

/-- If all directed cycles are longer than `2 * g`, with `g ≥ C` and `C * |V| ≤ g ^ k`, then `k` colours suffice. -/
theorem colourable_of_girth (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : V → V → Prop) (g : ℕ),
    (∀ (n : ℕ) (c : ZMod n → V), IsCycle G n c → 2 * g < n) → C ≤ g → C * (Fintype.card V : ℝ) ≤ (g:ℝ)^k → Colourable G k := by
  obtain ⟨C, hC, h⟩ := netdecomp k hk
  refine ⟨C, hC, ?_⟩
  intro V _ G g hG h1 h2
  obtain ⟨col, hcol⟩ := h V G g h1 h2
  refine ⟨col, ?_⟩
  rintro n c ⟨hn, hinj, hc⟩ ⟨b, hb⟩
  have hg : 1 ≤ g := by
    have : (0:ℝ) < g := lt_of_lt_of_le hC h1
    exact_mod_cast this
  set d : ℕ → V := fun i => c (i : ZMod n) with hd
  have hds : ∀ i, d i ∈ {w | col w = b} := fun i => hb _
  have hda : ∀ i, G (d i) (d (i+1)) := fun i => by have := hc (i : ZMod n); simp only [hd]; push_cast; exact this
  have hdn : d n = d 0 := by simp [hd]
  -- from `d 1` back to `d 0` there is a short walk
  obtain ⟨m, hm, e, e0, e1, he⟩ := hcol b (d 1) (d 0)
    ⟨n - 1, fun i => d (i + 1), rfl, by show d (n - 1 + 1) = d 0; rw [Nat.sub_add_cancel hn, hdn], fun i _ => hds _, fun i _ => hda _⟩
    ⟨1, d, rfl, rfl, fun i _ => hds _, fun i _ => hda _⟩
  obtain ⟨f, f0, f1, hf⟩ := (Walk.single (hda 0)).trans (⟨e, e0, e1, he⟩ : Walk G m (d 1) (d 0))
  obtain ⟨m', hm', d', hd', _⟩ := shortest (S := Set.univ) (1 + m) f (by omega) (fun _ _ => trivial) hf (by rw [f1, f0])
  have := hG m' d' hd'
  omega

/-- **Upper bound.** A digraph on `N` vertices that is not colourable with `k` colours has a directed cycle of length at most `C * N ^ (1/k)`. -/
theorem girth_upper (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : V → V → Prop), ¬ Colourable G k →
    ∃ (n : ℕ) (c : ZMod n → V), IsCycle G n c ∧ (n : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 / (k:ℝ)) := by
  obtain ⟨C, hC, h⟩ := colourable_of_girth k hk
  refine ⟨2 * (C + 2), by linarith, ?_⟩
  intro V _ G hno
  by_contra hcon
  have hne : Nonempty V := by
    by_contra hV
    exact hno ⟨fun v => absurd ⟨v⟩ hV, fun n c hc => absurd ⟨c 0⟩ hV⟩
  have hN : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set r := (Fintype.card V : ℝ) ^ (1 / (k:ℝ)) with hr
  have hs : 1 ≤ r := Real.one_le_rpow hN (by positivity)
  have hrk : r ^ k = Fintype.card V := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hk0.ne', Real.rpow_one]
  have hge : (C + 1) * r ≤ ⌈(C + 1) * r⌉₊ := Nat.le_ceil _
  have hlt : (⌈(C + 1) * r⌉₊ : ℝ) < (C + 1) * r + 1 := Nat.ceil_lt_add_one (by positivity)
  refine hno (h V G ⌈(C+1) * r⌉₊ ?_ ?_ ?_)
  · intro n c hc
    by_contra hn
    have h1 : (n:ℝ) ≤ 2 * ⌈(C+1) * r⌉₊ := by exact_mod_cast not_lt.mp hn
    exact hcon ⟨n, c, hc, by nlinarith⟩
  · nlinarith
  · rw [← hrk]
    have h1 : C ≤ (C+1)^k := by
      calc C ≤ C + 1 := by linarith
        _ ≤ (C+1)^k := le_self_pow₀ (by linarith) (by omega)
    calc C * r^k ≤ (C+1)^k * r^k := by gcongr
      _ = ((C+1) * r)^k := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hge k

/-! ### the lower bound of Keevash, Li, Mohar and Reed -/

/-- the directed cycle of length `r` with every vertex replaced by a copy of `G` -/
def blow {V : Type*} (r : ℕ) (G : V → V → Prop) : (ZMod r × V) → (ZMod r × V) → Prop :=
  fun u v => v.1 = u.1 + 1 ∨ (v.1 = u.1 ∧ G u.2 v.2)

lemma blow_girth {V : Type*} {r : ℕ} (hr : 2 ≤ r) {G : V → V → Prop} (hG : GirthGE G r) : GirthGE (blow r G) r := by
  intro n c hn hc heq
  by_contra hlt
  -- number of steps in the first coordinate
  have key : ∀ i ≤ n, ∃ s ≤ i, (c i).1 = (c 0).1 + (s : ZMod r) ∧ (s = 0 → ∀ j < i, (c (j+1)).1 = (c j).1 ∧ G (c j).2 (c (j+1)).2) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨0, le_refl _, by simp, fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ i ih =>
      intro hi
      obtain ⟨s, hs, h1, h2⟩ := ih (by omega)
      rcases hc i (by omega) with h | ⟨h, h'⟩
      · exact ⟨s+1, by omega, by rw [h, h1]; push_cast; ring, fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
      · refine ⟨s, by omega, by rw [h, h1], fun h0 j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact h2 h0 j hj
        · exact ⟨h, h'⟩
  obtain ⟨s, hs, h1, h2⟩ := key n (le_refl _)
  rw [heq] at h1
  have h3 : (s : ZMod r) = 0 := by simpa using h1.symm
  have h4 : r ∣ s := (ZMod.natCast_eq_zero_iff s r).mp h3
  have h5 : s = 0 := Nat.eq_zero_of_dvd_of_lt h4 (by omega)
  exact hlt (hG n (fun i => (c i).2) hn (fun i hi => (h2 h5 i hi).2) (by simp only [heq]))

/-- colouring with acyclic classes, in terms of closed walks -/
def Col {V : Type*} [Fintype V] (G : V → V → Prop) (k : ℕ) : Prop := ∃ col : V → Fin k, ∀ i, Acyc G (univ.filter fun v => col v = i)

lemma blow_col {V : Type*} [Fintype V] {r k : ℕ} [NeZero r] {G : V → V → Prop} (hG : ¬ Col G k) : ¬ Col (blow r G) (k+1) := by
  rintro ⟨col, hcol⟩
  have huse : ∀ (x : ZMod r) (b : Fin (k+1)), ∃ v, col (x, v) = b := by
    intro x b
    by_contra h
    have hb : ∀ v, col (x, v) ≠ b := fun v hv => h ⟨v, hv⟩
    refine hG ⟨fun v => (finSuccAboveEquiv b).symm ⟨col (x, v), hb v⟩, fun i n c hn hc ha heq => ?_⟩
    refine hcol ((finSuccAboveEquiv b i : {x // x ≠ b}) : Fin (k+1)) n (fun j => (x, c j)) hn (fun j hj => ?_) (fun j hj => Or.inr ⟨rfl, ha j hj⟩) (by simp only [heq])
    have h1 := (mem_filter.mp (hc j hj)).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← h1]; simp
  choose f hf using huse
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  refine hcol 0 r (fun i => ((i : ZMod r), f (i : ZMod r) 0)) hr (fun i _ => mem_filter.mpr ⟨mem_univ _, hf _ _⟩) (fun i _ => Or.inl (by push_cast; rfl)) (by simp)

/-- For all `r ≥ 2` and `k` there is a digraph on `r ^ k` vertices with all closed walks of length at least `r` and without colouring by `k` colours. -/
theorem lower_aux (r : ℕ) (hr : 2 ≤ r) (k : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop), Fintype.card V = r^k ∧ GirthGE G r ∧ ¬ Col G k := by
  haveI : NeZero r := ⟨by omega⟩
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ _ => False, by simp, fun n c hn hc _ => absurd (hc 0 hn) id, ?_⟩
    rintro ⟨col, _⟩; exact (col ()).elim0
  | succ k ih =>
    obtain ⟨V, inst, G, h1, h2, h3⟩ := ih
    refine ⟨ZMod r × V, inferInstance, blow r G, ?_, blow_girth hr h2, blow_col h3⟩
    rw [Fintype.card_prod, h1, ZMod.card, pow_succ]; ring


/-- **Lower bound** for the girth (Keevash, Li, Mohar and Reed). -/
theorem girth_lower (r : ℕ) (hr : 2 ≤ r) (k : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop), Fintype.card V = r^k ∧
    (∀ (n : ℕ) (c : ZMod n → V), IsCycle G n c → r ≤ n) ∧ ¬ Colourable G k := by
  obtain ⟨V, inst, G, h1, h2, h3⟩ := lower_aux r hr k
  refine ⟨V, inst, G, h1, ?_, ?_⟩
  · rintro n c ⟨hn, _, hc⟩
    refine h2 n (fun k => c (k : ZMod n)) hn (fun k _ => ?_) (by simp)
    have := hc (k : ZMod n); push_cast; exact this
  · rintro ⟨col, hcol⟩
    refine h3 ⟨col, fun i n c hn hc ha heq => ?_⟩
    obtain ⟨m, _, d, hd, hS⟩ := shortest (S := {v | col v = i}) n c hn (fun j hj => (mem_filter.mp (hc j hj)).2) ha heq
    exact hcol m d hd ⟨i, hS⟩

/-- **The decomposition theorem is sharp up to the constant.** For `r ≥ 2` there is a digraph on `r ^ k` vertices such that every colouring
with `k` colours has two vertices in one strongly connected component of a colour class at distance at least `r - 1`. -/
theorem netdecomp_sharp (r : ℕ) (hr : 2 ≤ r) (k : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop), Fintype.card V = r^k ∧
    ∀ col : V → Fin k, ∃ i u v, Reach G {w | col w = i} u v ∧ Reach G {w | col w = i} v u ∧ ∀ n, Walk G n u v → r ≤ n + 1 := by
  obtain ⟨V, inst, G, h1, h2, h3⟩ := lower_aux r hr k
  refine ⟨V, inst, G, h1, fun col => ?_⟩
  by_contra hcon
  refine h3 ⟨col, fun i n c hn hc ha heq => hcon ⟨i, c 1, c 0, ?_, ?_, ?_⟩⟩
  · exact ⟨n - 1, fun j => c (j + 1), rfl, by show c (n - 1 + 1) = c 0; rw [Nat.sub_add_cancel hn, heq],
      fun j hj => (mem_filter.mp (hc (j+1) (by omega))).2, fun j hj => ha (j+1) (by omega)⟩
  · exact ⟨1, c, rfl, rfl, fun j hj => (mem_filter.mp (hc j (by omega))).2, fun j hj => ha j (by omega)⟩
  · intro m hm
    obtain ⟨f, f0, f1, hf⟩ := (Walk.single (ha 0 hn)).trans hm
    have := h2 (1 + m) f (by omega) hf (by rw [f1, f0])
    omega

end Decomp
