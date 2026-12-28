import RePairBound.AllPowers

/-! Theorem 6 of paper 4: every grammar has an equivalent one of small depth. Paths on which length and number of copies keep their logarithms, binary blocks along these paths, and the size. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP.Bal
variable {α : Type*} (g : Grammar α)
/-! ### Copies and the paths on which length and number of copies hardly change -/
/-- a variable that is used and has a nonempty word -/
def Good (v : g.V) : Prop := (∃ o, g.At v o) ∧ g.exp v ≠ []
/-- positions of the copies -/
noncomputable def pos (v : g.V) : Finset ℤ := (Icc (0:ℤ) (g.exp g.start).length).filter fun o => g.At v o
variable {g}
lemma mem_pos {v : g.V} {o : ℤ} : o ∈ pos g v ↔ g.At v o := by
  unfold pos; rw [mem_filter, mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 := (g.at_word rfl h).1; have h2 := (g.at_word rfl h).2.1; omega
lemma ch_len {v u : g.V} {i : ℕ} (hu : (g.rhs v)[i]? = some (Sum.inr u)) : (g.exp u).length ≤ (g.exp v).length := by
  have := g.off_inr v hu; have := g.off_nonneg v i; omega
lemma Good.child {v u : g.V} {i : ℕ} (hv : Good g v) (hu : (g.rhs v)[i]? = some (Sum.inr u)) (h : g.exp u ≠ []) : Good g u := by
  obtain ⟨⟨o, ho⟩, _⟩ := hv; exact ⟨⟨_, Grammar.At.child ho hu⟩, h⟩
lemma Good.len {v : g.V} (hv : Good g v) : 1 ≤ (g.exp v).length := List.length_pos_iff.2 hv.2
lemma Good.le {v : g.V} (hv : Good g v) : (g.exp v).length ≤ (g.exp g.start).length := by
  obtain ⟨⟨o, ho⟩, _⟩ := hv
  have h1 := (g.at_word rfl ho).1; have h2 := (g.at_word rfl ho).2.1; omega
lemma Good.pos {v : g.V} (hv : Good g v) : 1 ≤ (pos g v).card := by
  obtain ⟨⟨o, ho⟩, _⟩ := hv; exact card_pos.2 ⟨o, mem_pos.2 ho⟩
lemma Good.rhs {v : g.V} (hv : Good g v) : 1 ≤ (g.rhs v).length := by
  rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff]; intro h; exact hv.2 (by rw [Grammar.exp_eq, h]; rfl)
lemma pos_le (v : g.V) : (pos g v).card ≤ (g.exp g.start).length + 1 := by
  refine (card_filter_le _ _).trans ?_; rw [Int.card_Icc]; omega
lemma pos_child {v u : g.V} {i : ℕ} (hu : (g.rhs v)[i]? = some (Sum.inr u)) : (pos g v).card ≤ (pos g u).card :=
  card_le_card_of_injOn (fun o => o + g.off v i) (fun o ho => mem_coe.2 (mem_pos.2 (Grammar.At.child (mem_pos.1 (mem_coe.1 ho)) hu))) fun a _ b _ h => by have h : a + g.off v i = b + g.off v i := h; omega
lemma pos_two {v v' u : g.V} {i i' : ℕ} (hu : (g.rhs v)[i]? = some (Sum.inr u)) (hu' : (g.rhs v')[i']? = some (Sum.inr u)) (l0 : 1 ≤ (g.exp u).length) (ne : v ≠ v') : (pos g v).card + (pos g v').card ≤ (pos g u).card := by
  have i1 : Function.Injective fun o => o + g.off v i := fun a b h => by have h : a + g.off v i = b + g.off v i := h; omega
  have i2 : Function.Injective fun o => o + g.off v' i' := fun a b h => by have h : a + g.off v' i' = b + g.off v' i' := h; omega
  rw [← card_image_of_injective (pos g v) i1, ← card_image_of_injective (pos g v') i2, ← card_union_of_disjoint]
  · refine card_le_card (union_subset ?_ ?_)
    · intro x hx; obtain ⟨o, ho, rfl⟩ := mem_image.1 hx; exact mem_pos.2 (Grammar.At.child (mem_pos.1 ho) hu)
    · intro x hx; obtain ⟨o, ho, rfl⟩ := mem_image.1 hx; exact mem_pos.2 (Grammar.At.child (mem_pos.1 ho) hu')
  · rw [disjoint_left]; intro x hx hx'
    obtain ⟨o, ho, rfl⟩ := mem_image.1 hx; obtain ⟨o', ho', ep⟩ := mem_image.1 hx'
    have ep : o' + g.off v' i' = o + g.off v i := ep
    have ho := mem_pos.1 ho; have ho' := mem_pos.1 ho'
    have s1 : g.St (o + g.off v i) (v, o) (u, o + g.off v i) := ⟨⟨i, hu, rfl⟩, le_rfl, by show o + g.off v i < o + g.off v i + ((g.exp u).length:ℤ); omega⟩
    have s2 : g.St (o + g.off v i) (v', o') (u, o + g.off v i) := ⟨⟨i', hu', ep.symm⟩, le_rfl, by show o + g.off v i < o + g.off v i + ((g.exp u).length:ℤ); omega⟩
    have := g.par1 (g.reach ho (g.st_up s1).1 (g.st_up s1).2) (g.reach ho' (g.st_up s2).1 (g.st_up s2).2) s1 s2
    exact ne (congrArg Prod.fst this)
lemma log_two {a b c : ℕ} (a0 : 1 ≤ a) (b0 : 1 ≤ b) (h : a + b ≤ c) (h1 : Nat.log 2 a = Nat.log 2 c) (h2 : Nat.log 2 b = Nat.log 2 c) : False := by
  have x := Nat.pow_log_le_self 2 (x := a) (by omega); have y := Nat.pow_log_le_self 2 (x := b) (by omega)
  have z := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) c
  rw [h1] at x; rw [h2] at y; rw [pow_succ] at z; omega
/-- a reference along which neither the length nor the number of copies changes its logarithm -/
def Sc (v : g.V) (i : ℕ) (u : g.V) : Prop := (g.rhs v)[i]? = some (Sum.inr u) ∧ Good g v ∧ Good g u ∧ Nat.log 2 (g.exp u).length = Nat.log 2 (g.exp v).length ∧ Nat.log 2 (pos g v).card = Nat.log 2 (pos g u).card
lemma sc_out {v u u' : g.V} {i i' : ℕ} (h : Sc v i u) (h' : Sc v i' u') : i = i' ∧ u = u' := by
  have key : ∀ {i i' : ℕ} {u u' : g.V}, Sc v i u → Sc v i' u' → ¬ i < i' := by
    intro i i' u u' h h' c
    have a := g.off_inr v h.1; have b := g.off_inr v h'.1; have m := g.off_mono v (show i+1 ≤ i' by omega); have z := g.off_nonneg v i
    exact log_two h.2.2.1.len h'.2.2.1.len (by omega) h.2.2.2.1 h'.2.2.2.1
  have a := key h h'; have b := key h' h
  obtain rfl : i = i' := by omega
  have := h.1.symm.trans h'.1; simp only [Option.some.injEq, Sum.inr.injEq] at this; exact ⟨rfl, this⟩
lemma sc_in {v v' u : g.V} {i i' : ℕ} (h : Sc v i u) (h' : Sc v' i' u) : v = v' := by
  by_contra ne
  exact log_two h.2.1.pos h'.2.1.pos (pos_two h.1 h'.1 h.2.2.1.len ne) h.2.2.2.2 h'.2.2.2.2
lemma Sc.lt {v u : g.V} {i : ℕ} (h : Sc v i u) : g.rk u < g.rk v := g.acyclic v u (List.mem_of_getElem? h.1)
/-! ### Going along a path -/
def Has (v : g.V) : Prop := ∃ u i, Sc v i u
noncomputable def nx (v : g.V) : g.V := if h : Has v then h.choose else v
noncomputable def ix (v : g.V) : ℕ := if h : Has v then h.choose_spec.choose else 0
lemma sc {v : g.V} (h : Has v) : Sc v (ix v) (nx v) := by unfold ix nx; rw [dif_pos h, dif_pos h]; exact h.choose_spec.choose_spec
/-- the number of steps to the end of the path -/
noncomputable def d (v : g.V) : ℕ := if h : Has v then d (nx v) + 1 else 0
termination_by g.rk v
decreasing_by exact (sc h).lt
lemma d_has {v : g.V} (h : Has v) : d v = d (nx v) + 1 := by rw [d, dif_pos h]
lemma d_not {v : g.V} (h : ¬ Has v) : d v = 0 := by rw [d, dif_neg h]
lemma has_of {v : g.V} (h : 0 < d v) : Has v := by by_contra c; rw [d_not c] at h; omega
lemma d_it : ∀ (c : ℕ) (v : g.V), c ≤ d v → d (nx^[c] v) = d v - c
  | 0, v, _ => rfl
  | c+1, v, h => by
    have e := d_has (has_of (v := v) (by omega))
    rw [Function.iterate_succ_apply, d_it c (nx v) (by omega)]; omega
lemma it_inj : ∀ (c : ℕ) (v v' : g.V), c ≤ d v → c ≤ d v' → nx^[c] v = nx^[c] v' → v = v'
  | 0, v, v', _, _, h => h
  | c+1, v, v', h, h', e => by
    have a := has_of (v := v) (by omega); have a' := has_of (v := v') (by omega)
    have b := d_has a; have b' := d_has a'
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at e
    have := it_inj c _ _ (by omega) (by omega) e
    exact sc_in (sc a) (this ▸ sc a')
/-- a rank for whole paths -/
noncomputable def ph (v : g.V) : ℕ := Nat.log 2 (g.exp v).length + (Nat.log 2 ((g.exp g.start).length + 1) - Nat.log 2 (pos g v).card)
lemma it_good : ∀ (c : ℕ) (v : g.V), c ≤ d v → Good g v → Good g (nx^[c] v) ∧ ph (nx^[c] v) = ph v
  | 0, v, _, h => ⟨h, rfl⟩
  | c+1, v, h, hv => by
    have a := has_of (v := v) (by omega); have b := d_has a; have s := sc a
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := it_good c (nx v) (by omega) s.2.2.1
    refine ⟨h1, h2.trans ?_⟩
    unfold ph; rw [s.2.2.2.1, s.2.2.2.2]
lemma ph_drop {v u : g.V} {i : ℕ} (hv : Good g v) (hu : (g.rhs v)[i]? = some (Sum.inr u)) (h : g.exp u ≠ []) (ns : ¬ Sc v i u) : ph u + 1 ≤ ph v := by
  have gu := hv.child hu h
  have a := Nat.log_mono_right (b := 2) (ch_len hu); have b := Nat.log_mono_right (b := 2) (pos_child hu); have c := Nat.log_mono_right (b := 2) (pos_le u)
  have : ¬ (Nat.log 2 (g.exp u).length = Nat.log 2 (g.exp v).length ∧ Nat.log 2 (pos g v).card = Nat.log 2 (pos g u).card) := fun k => ns ⟨hu, hv, gu, k.1, k.2⟩
  unfold ph; omega
lemma ph_le {v : g.V} (hv : Good g v) : ph v ≤ 2 * Nat.log 2 ((g.exp g.start).length + 1) := by
  have a := Nat.log_mono_right (b := 2) (show (g.exp v).length ≤ (g.exp g.start).length + 1 from hv.le.trans (Nat.le_succ _)); unfold ph; omega
lemma card_good : (univ.filter (Good g)).card ≤ g.size := by
  rw [card_eq_sum_ones]; unfold Grammar.size
  exact (sum_le_sum fun v hv => (mem_filter.1 hv).2.rhs).trans (sum_le_sum_of_subset (filter_subset _ _))
lemma d_lt {v : g.V} (hv : Good g v) : d v < g.size := by
  refine lt_of_lt_of_le ?_ card_good
  have : (range (d v + 1)).card ≤ (univ.filter (Good g)).card := card_le_card_of_injOn (fun c => nx^[c] v) (fun c hc => by
      have hc := mem_range.1 (mem_coe.1 hc); exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (it_good c v (by omega) hv).1⟩)) fun a ha b hb e => by
    have ha := mem_range.1 (mem_coe.1 ha); have hb := mem_range.1 (mem_coe.1 hb)
    have x := d_it a v (by omega); have y := d_it b v (by omega); have e : nx^[a] v = nx^[b] v := e
    rw [e] at x; omega
  rw [card_range] at this; omega
/-! ### Binary blocks -/
def tz (m : ℕ) : ℕ := m.factorization 2
lemma tz_dvd (m : ℕ) : 2^tz m ∣ m := Nat.ordProj_dvd m 2
lemma tz_le {m : ℕ} (h : 0 < m) : 2^tz m ≤ m := Nat.le_of_dvd h (tz_dvd m)
lemma tz_not {m : ℕ} (h : 0 < m) : ¬ 2^(tz m + 1) ∣ m := Nat.pow_succ_factorization_not_dvd (by omega) Nat.prime_two
lemma tz_eq {i q : ℕ} (h : ¬ 2 ∣ q) : tz (2^i * q) = i := by
  have q0 : 0 < q := by rcases Nat.eq_zero_or_pos q with rfl | c
                        · exact absurd (dvd_zero 2) h
                        · exact c
  have m0 : 0 < 2^i * q := by positivity
  rcases lt_trichotomy (tz (2^i * q)) i with c | c | c
  · exact absurd ((pow_dvd_pow 2 c).trans (Dvd.intro _ rfl)) (tz_not m0)
  · exact c
  · have := (pow_dvd_pow 2 (show i + 1 ≤ tz (2^i * q) from c)).trans (tz_dvd _)
    rw [pow_succ] at this
    exact absurd (Nat.dvd_of_mul_dvd_mul_left (by positivity) this) h
lemma tz_sub {m i : ℕ} (h : 0 < m) (hi : i < tz m) : 2^i < m ∧ tz (m - 2^i) = i := by
  obtain ⟨q, hq⟩ := tz_dvd m
  obtain ⟨e, he⟩ : ∃ e, tz m = i + 1 + e := ⟨tz m - i - 1, by omega⟩
  have q0 : 0 < q := by rcases Nat.eq_zero_or_pos q with rfl | c
                        · omega
                        · exact c
  have m1 : m = 2^i * (2 * (2^e * q)) := by conv_lhs => rw [hq, he, pow_add, pow_succ]
                                            ring
  have p1 : 0 < 2^e * q := by positivity
  have p2 : 0 < 2^i := by positivity
  have : m - 2^i = 2^i * (2 * (2^e * q) - 1) := by rw [Nat.mul_sub, mul_one, ← m1]
  refine ⟨?_, by rw [this]; exact tz_eq (by omega)⟩
  rw [m1]; nlinarith
/-- the number of ones in binary -/
def pc (m : ℕ) : ℕ := if h : m = 0 then 0 else pc (m - 2^tz m) + 1
termination_by m
decreasing_by have : 0 < 2^tz m := by positivity
              omega
lemma pc_pos {m : ℕ} (h : 0 < m) : pc m = pc (m - 2^tz m) + 1 := by rw [pc, dif_neg (by omega)]
lemma pc_le : ∀ (s t m : ℕ), 2^t ∣ m → m < 2^(t+s) → pc m ≤ s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro t m h1 h2
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · rw [pc]; simp
    have a := tz_le m0
    have t1 : t ≤ tz m := by
      by_contra c; push Not at c
      exact tz_not m0 ((pow_dvd_pow 2 (by omega)).trans h1)
    have t2 : tz m < t + s := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (a.trans_lt h2)
    have h3 : 2^(tz m + 1) ∣ m - 2^tz m := by
      obtain ⟨q, hq⟩ := tz_dvd m
      have o : ¬ 2 ∣ q := fun ⟨r, hr⟩ => tz_not m0 ⟨r, by rw [pow_succ, mul_assoc, ← hr]; exact hq⟩
      refine ⟨(q-1)/2, ?_⟩
      have : 2 * ((q-1)/2) = q - 1 := by omega
      rw [pow_succ, mul_assoc, this, Nat.mul_sub, mul_one, ← hq]
    have := ih (s - (tz m + 1 - t)) (by omega) (tz m + 1) (m - 2^tz m) h3 (by rw [show tz m + 1 + (s - (tz m + 1 - t)) = t + s by omega]; omega)
    rw [pc_pos m0]; omega
/-! ### The words along a path -/
def wo (l : List (α ⊕ g.V)) : List α := l.flatMap g.sym
noncomputable def pre (v : g.V) : List (α ⊕ g.V) := (g.rhs v).take (ix v)
noncomputable def post (v : g.V) : List (α ⊕ g.V) := (g.rhs v).drop (ix v + 1)
noncomputable def pw : ℕ → g.V → List α
  | 0, _ => []
  | c+1, v => wo (pre v) ++ pw c (nx v)
noncomputable def qw : ℕ → g.V → List α
  | 0, _ => []
  | c+1, v => qw c (nx v) ++ wo (post v)
lemma split {v : g.V} (h : Has v) : g.rhs v = pre v ++ Sum.inr (nx v) :: post v := by
  obtain ⟨hi, hu⟩ := List.getElem?_eq_some_iff.1 (sc h).1
  unfold pre post; rw [← hu, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
lemma exp_one {v : g.V} (h : Has v) : g.exp v = wo (pre v) ++ (g.exp (nx v) ++ wo (post v)) := by
  rw [Grammar.exp_eq, split h, List.flatMap_append, List.flatMap_cons]; rfl
lemma pw_add : ∀ (a b : ℕ) (v : g.V), pw (a+b) v = pw a v ++ pw b (nx^[a] v)
  | 0, b, v => by rw [Nat.zero_add]; rfl
  | a+1, b, v => by rw [show a+1+b = (a+b)+1 by omega, pw, pw, pw_add a b (nx v), List.append_assoc, Function.iterate_succ_apply]
lemma qw_add : ∀ (a b : ℕ) (v : g.V), qw (a+b) v = qw b (nx^[a] v) ++ qw a v
  | 0, b, v => by rw [Nat.zero_add]; simp [qw]
  | a+1, b, v => by rw [show a+1+b = (a+b)+1 by omega, qw, qw, qw_add a b (nx v), List.append_assoc, Function.iterate_succ_apply]
lemma exp_it : ∀ (c : ℕ) (v : g.V), c ≤ d v → g.exp v = pw c v ++ (g.exp (nx^[c] v) ++ qw c v)
  | 0, v, _ => by simp [pw, qw]
  | c+1, v, h => by
    have a := has_of (v := v) (by omega); have b := d_has a
    rw [exp_one a, exp_it c (nx v) (by omega), pw, qw, Function.iterate_succ_apply]; simp only [List.append_assoc]
lemma pw_bin (v : g.V) : ∀ t : ℕ, pw (2^t) v = wo (pre v) ++ (List.range t).flatMap fun i => pw (2^i) (nx^[2^i] v)
  | 0 => by simp [pw]
  | t+1 => by rw [pow_succ, mul_two, pw_add, pw_bin v t, List.range_succ, List.flatMap_append]; simp
lemma qw_bin (v : g.V) : ∀ t : ℕ, qw (2^t) v = ((List.range t).reverse.flatMap fun i => qw (2^i) (nx^[2^i] v)) ++ wo (post v)
  | 0 => by simp [qw]
  | t+1 => by rw [pow_succ, mul_two, qw_add, qw_bin v t, List.range_succ, List.reverse_append]; simp
/-! ### The balanced grammar
For a variable `v` there are the variables `(v,0)` for its word, `(v,1)` for the rule at the end of a path, `(v,2)` and `(v,3)` for the parts of the rule left and right of the path,
`(v,4)` and `(v,5)` for all left and all right parts from `v` on, `(v,6)` and `(v,7)` for binary blocks of these parts. -/
noncomputable def tr : α ⊕ g.V → List (α ⊕ (g.V × Fin 8))
  | Sum.inl a => [Sum.inl a]
  | Sum.inr w => if g.exp w = [] then [] else [Sum.inr (w, 0)]
noncomputable def ru (v : g.V) (k : Fin 8) : List (α ⊕ (g.V × Fin 8)) :=
  if Good g v then match k with
    | 0 => [Sum.inr (v, 4), Sum.inr (nx^[d v] v, 1), Sum.inr (v, 5)]
    | 1 => if Has v then [] else (g.rhs v).flatMap tr
    | 2 => if Has v then (pre v).flatMap tr else []
    | 3 => if Has v then (post v).flatMap tr else []
    | 4 => if Has v then [Sum.inr (v, 6), Sum.inr (nx^[2^tz (d v)] v, 4)] else []
    | 5 => if Has v then [Sum.inr (nx^[2^tz (d v)] v, 5), Sum.inr (v, 7)] else []
    | 6 => if Has v then Sum.inr (v, 2) :: (List.range (tz (d v))).map (fun i => Sum.inr (nx^[2^i] v, 6)) else []
    | 7 => if Has v then (List.range (tz (d v))).reverse.map (fun i => Sum.inr (nx^[2^i] v, 7)) ++ [Sum.inr (v, 3)] else []
  else []
noncomputable def lev (v : g.V) (k : Fin 8) : ℕ := match k with
  | 0 => 2 * Nat.log 2 g.size + 5
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => Nat.log 2 g.size + 3 + pc (d v)
  | 5 => Nat.log 2 g.size + 3 + pc (d v)
  | 6 => 2 + tz (d v)
  | 7 => 2 + tz (d v)
lemma tz_log {v : g.V} (hv : Good g v) : tz (d v) ≤ Nat.log 2 g.size := by
  rcases Nat.eq_zero_or_pos (d v) with h | h
  · rw [h]; simp [tz]
  · exact Nat.le_log_of_pow_le (by norm_num) ((tz_le h).trans (d_lt hv).le)
lemma pc_log {v : g.V} (hv : Good g v) : pc (d v) ≤ Nat.log 2 g.size + 1 :=
  pc_le _ 0 _ (by simp) (by rw [Nat.zero_add]; exact (d_lt hv).trans (Nat.lt_pow_succ_log_self (by norm_num) _))
lemma lev_le {v : g.V} (hv : Good g v) (k : Fin 8) : 1 ≤ lev v k ∧ lev v k ≤ 2 * Nat.log 2 g.size + 5 := by
  have a := tz_log hv; have b := pc_log hv
  match k with
  | 0 => unfold lev; simp only; omega
  | 1 => unfold lev; simp only; omega
  | 2 => unfold lev; simp only; omega
  | 3 => unfold lev; simp only; omega
  | 4 => unfold lev; simp only; omega
  | 5 => unfold lev; simp only; omega
  | 6 => unfold lev; simp only; omega
  | 7 => unfold lev; simp only; omega
noncomputable def ra (x : g.V × Fin 8) : ℕ := if Good g x.1 then (2 * Nat.log 2 g.size + 6) * ph x.1 + lev x.1 x.2 else 0
lemma ra_same {v u : g.V} {k k' : Fin 8} (hv : Good g v) (hu : Good g u) (e : ph u = ph v) (h : lev u k' < lev v k) : ra (u, k') < ra (v, k) := by
  unfold ra; rw [if_pos hv, if_pos hu]; simp only; rw [e]; omega
lemma ra_drop {v u : g.V} {k k' : Fin 8} (hv : Good g v) (hu : Good g u) (e : ph u + 1 ≤ ph v) : ra (u, k') < ra (v, k) := by
  have a := (lev_le hu k').2; have b := (lev_le hv k).1
  have c := Nat.mul_le_mul_left (2 * Nat.log 2 g.size + 6) e; rw [Nat.mul_add, mul_one] at c
  unfold ra; rw [if_pos hv, if_pos hu]; simp only; omega
/-- the symbols of a rule that do not lie on the path -/
lemma pre_ns {v w : g.V} (h : Has v) (hw : Sum.inr w ∈ pre v) : ∃ i, (g.rhs v)[i]? = some (Sum.inr w) ∧ ¬ Sc v i w := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
  unfold pre at hi; rw [List.getElem?_take] at hi
  split_ifs at hi with c
  exact ⟨i, hi, fun s => by have := (sc_out s (sc h)).1; omega⟩
lemma post_ns {v w : g.V} (h : Has v) (hw : Sum.inr w ∈ post v) : ∃ i, (g.rhs v)[i]? = some (Sum.inr w) ∧ ¬ Sc v i w := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
  unfold post at hi; rw [List.getElem?_drop] at hi
  exact ⟨_, hi, fun s => by have := (sc_out s (sc h)).1; omega⟩
lemma rhs_ns {v w : g.V} (h : ¬ Has v) (hw : Sum.inr w ∈ g.rhs v) : ∃ i, (g.rhs v)[i]? = some (Sum.inr w) ∧ ¬ Sc v i w := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
  exact ⟨i, hi, fun s => h ⟨w, i, s⟩⟩
lemma tr_ra {v : g.V} (hv : Good g v) (k : Fin 8) {l : List (α ⊕ g.V)} (hl : ∀ w, Sum.inr w ∈ l → ∃ i, (g.rhs v)[i]? = some (Sum.inr w) ∧ ¬ Sc v i w) {x : g.V × Fin 8} (hx : Sum.inr x ∈ l.flatMap tr) : ra x < ra (v, k) := by
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 hx
  rcases c with a | w
  · simp [tr] at h
  · unfold tr at h; simp only at h
    split_ifs at h with e
    · simp at h
    · simp only [List.mem_singleton, Sum.inr.injEq] at h; subst h
      obtain ⟨i, h1, h2⟩ := hl w hc
      exact ra_drop hv (hv.child h1 e) (ph_drop hv h1 e h2)
lemma ac (x u : g.V × Fin 8) (hu : Sum.inr u ∈ ru x.1 x.2) : ra u < ra x := by
  obtain ⟨v, k⟩ := x
  simp only at hu
  unfold ru at hu
  by_cases hv : Good g v
  swap
  · rw [if_neg hv] at hu; simp at hu
  rw [if_pos hv] at hu
  have b := pc_log hv; have a := tz_log hv
  match k, hu with
  | 0, hu =>
    simp only [List.mem_cons, Sum.inr.injEq, List.not_mem_nil, or_false] at hu
    obtain ⟨g1, p1⟩ := it_good (d v) v le_rfl hv
    rcases hu with rfl | rfl | rfl
    · exact ra_same hv hv rfl (by unfold lev; simp only; omega)
    · exact ra_same hv g1 p1 (by unfold lev; simp only; omega)
    · exact ra_same hv hv rfl (by unfold lev; simp only; omega)
  | 1, hu =>
    simp only at hu; split_ifs at hu with h
    · simp at hu
    · exact tr_ra hv 1 (fun w => rhs_ns h) hu
  | 2, hu =>
    simp only at hu; split_ifs at hu with h
    · exact tr_ra hv 2 (fun w => pre_ns h) hu
    · simp at hu
  | 3, hu =>
    simp only at hu; split_ifs at hu with h
    · exact tr_ra hv 3 (fun w => post_ns h) hu
    · simp at hu
  | 4, hu =>
    simp only at hu; split_ifs at hu with h
    · have d0 : 0 < d v := by have := d_has h; omega
      have c := tz_le d0
      obtain ⟨g1, p1⟩ := it_good _ v c hv
      simp only [List.mem_cons, Sum.inr.injEq, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ra_same hv hv rfl (by unfold lev; simp only; omega)
      · exact ra_same hv g1 p1 (by unfold lev; simp only; rw [d_it _ _ c, pc_pos d0]; omega)
    · simp at hu
  | 5, hu =>
    simp only at hu; split_ifs at hu with h
    · have d0 : 0 < d v := by have := d_has h; omega
      have c := tz_le d0
      obtain ⟨g1, p1⟩ := it_good _ v c hv
      simp only [List.mem_cons, Sum.inr.injEq, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ra_same hv g1 p1 (by unfold lev; simp only; rw [d_it _ _ c, pc_pos d0]; omega)
      · exact ra_same hv hv rfl (by unfold lev; simp only; omega)
    · simp at hu
  | 6, hu =>
    simp only at hu; split_ifs at hu with h
    · have d0 : 0 < d v := by have := d_has h; omega
      simp only [List.mem_cons, Sum.inr.injEq, List.mem_map, List.mem_range] at hu
      rcases hu with rfl | ⟨i, hi, rfl⟩
      · exact ra_same hv hv rfl (by unfold lev; simp only; omega)
      · obtain ⟨c, e⟩ := tz_sub d0 hi
        obtain ⟨g1, p1⟩ := it_good _ v c.le hv
        exact ra_same hv g1 p1 (by unfold lev; simp only; rw [d_it _ _ c.le, e]; omega)
    · simp at hu
  | 7, hu =>
    simp only at hu; split_ifs at hu with h
    · have d0 : 0 < d v := by have := d_has h; omega
      simp only [List.mem_append, List.mem_reverse, Sum.inr.injEq, List.mem_map, List.mem_range, List.mem_singleton] at hu
      rcases hu with ⟨i, hi, rfl⟩ | rfl
      · obtain ⟨c, e⟩ := tz_sub d0 hi
        obtain ⟨g1, p1⟩ := it_good _ v c.le hv
        exact ra_same hv g1 p1 (by unfold lev; simp only; rw [d_it _ _ c.le, e]; omega)
      · exact ra_same hv hv rfl (by unfold lev; simp only; omega)
    · simp at hu
variable (g) in
/-- the balanced grammar -/
@[reducible] noncomputable def bal : Grammar α where
  V := g.V × Fin 8
  fin := inferInstance
  rhs := fun x => ru x.1 x.2
  rk := ra
  start := (g.start, 0)
  acyclic := ac
/-- the words of its variables -/
noncomputable def val (x : g.V × Fin 8) : List α := if Good g x.1 then match x.2 with
    | 0 => g.exp x.1
    | 1 => if Has x.1 then [] else g.exp x.1
    | 2 => if Has x.1 then wo (pre x.1) else []
    | 3 => if Has x.1 then wo (post x.1) else []
    | 4 => pw (d x.1) x.1
    | 5 => qw (d x.1) x.1
    | 6 => if Has x.1 then pw (2^tz (d x.1)) x.1 else []
    | 7 => if Has x.1 then qw (2^tz (d x.1)) x.1 else []
  else []
noncomputable def sv : α ⊕ (g.V × Fin 8) → List α := Sum.elim (fun a => [a]) val
lemma tr_val {v : g.V} (hv : Good g v) {l : List (α ⊕ g.V)} (hl : ∀ w, Sum.inr w ∈ l → Sum.inr w ∈ g.rhs v) : (l.flatMap tr).flatMap sv = wo l := by
  unfold wo; rw [List.flatMap_assoc]
  refine List.flatMap_congr fun c hc => ?_
  rcases c with a | w
  · rfl
  · unfold tr; simp only
    split_ifs with e
    · show [] = g.exp w; rw [e]
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (hl w hc)
      rw [List.flatMap_singleton]; show val (w, 0) = g.exp w
      unfold val; rw [if_pos (hv.child hi e)]
lemma val_eq (x : g.V × Fin 8) : (ru x.1 x.2).flatMap sv = val x := by
  obtain ⟨v, k⟩ := x
  simp only
  by_cases hv : Good g v
  swap
  · unfold ru val; rw [if_neg hv, if_neg hv]; rfl
  have V : ∀ (u : g.V) (k : Fin 8), sv (Sum.inr (u, k) : α ⊕ (g.V × Fin 8)) = val (u, k) := fun _ _ => rfl
  have ep : ¬ Has (nx^[d v] v) := fun h => by have := d_has h; have := d_it (d v) v le_rfl; omega
  obtain ⟨g1, _⟩ := it_good (d v) v le_rfl hv
  match k with
  | 0 =>
    unfold ru; rw [if_pos hv]; simp only
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_singleton, V, V, V]
    unfold val; rw [if_pos hv, if_pos hv, if_pos hv, if_pos g1]; simp only; rw [if_neg ep]
    exact (exp_it (d v) v le_rfl).symm
  | 1 =>
    unfold ru val; rw [if_pos hv, if_pos hv]; simp only
    split_ifs with h
    · rfl
    · rw [tr_val hv fun w hw => hw, Grammar.exp_eq]; rfl
  | 2 =>
    unfold ru val; rw [if_pos hv, if_pos hv]; simp only
    split_ifs with h
    · exact tr_val hv fun w hw => List.mem_of_mem_take hw
    · rfl
  | 3 =>
    unfold ru val; rw [if_pos hv, if_pos hv]; simp only
    split_ifs with h
    · exact tr_val hv fun w hw => List.mem_of_mem_drop hw
    · rfl
  | 4 =>
    unfold ru; rw [if_pos hv]; simp only
    split_ifs with h
    · have d0 : 0 < d v := by have := d_has h; omega
      have c := tz_le d0
      obtain ⟨g2, _⟩ := it_good _ v c hv
      rw [List.flatMap_cons, List.flatMap_singleton, V, V]
      unfold val; rw [if_pos hv, if_pos hv, if_pos g2]; simp only
      rw [if_pos h, d_it _ _ c, ← pw_add, Nat.add_sub_cancel' c]
    · unfold val; rw [if_pos hv]; simp only; rw [d_not h]; rfl
  | 5 =>
    unfold ru; rw [if_pos hv]; simp only
    split_ifs with h
    · have d0 : 0 < d v := by have := d_has h; omega
      have c := tz_le d0
      obtain ⟨g2, _⟩ := it_good _ v c hv
      rw [List.flatMap_cons, List.flatMap_singleton, V, V]
      unfold val; rw [if_pos hv, if_pos hv, if_pos g2]; simp only
      rw [if_pos h, d_it _ _ c, ← qw_add, Nat.add_sub_cancel' c]
    · unfold val; rw [if_pos hv]; simp only; rw [d_not h]; rfl
  | 6 =>
    unfold ru; rw [if_pos hv]; simp only
    split_ifs with h
    · have d0 : 0 < d v := by have := d_has h; omega
      rw [List.flatMap_cons, List.flatMap_map, V]
      have e1 : val (v, 2) = wo (pre v) := by unfold val; rw [if_pos hv]; simp only; rw [if_pos h]
      have e2 : val (v, 6) = pw (2^tz (d v)) v := by unfold val; rw [if_pos hv]; simp only; rw [if_pos h]
      rw [e1, e2, pw_bin]; congr 1
      refine List.flatMap_congr fun i hi => ?_
      obtain ⟨c, e⟩ := tz_sub d0 (List.mem_range.1 hi)
      obtain ⟨g2, _⟩ := it_good _ v c.le hv
      have d1 := d_it _ v c.le
      rw [V]; unfold val; rw [if_pos g2]; simp only; rw [if_pos (has_of (by omega)), d1, e]
    · unfold val; rw [if_pos hv]; simp only; rw [if_neg h]; rfl
  | 7 =>
    unfold ru; rw [if_pos hv]; simp only
    split_ifs with h
    · have d0 : 0 < d v := by have := d_has h; omega
      rw [List.flatMap_append, List.flatMap_map, List.flatMap_singleton, V]
      have e1 : val (v, 3) = wo (post v) := by unfold val; rw [if_pos hv]; simp only; rw [if_pos h]
      have e2 : val (v, 7) = qw (2^tz (d v)) v := by unfold val; rw [if_pos hv]; simp only; rw [if_pos h]
      rw [e1, e2, qw_bin]; congr 1
      refine List.flatMap_congr fun i hi => ?_
      obtain ⟨c, e⟩ := tz_sub d0 (List.mem_range.1 (List.mem_reverse.1 hi))
      obtain ⟨g2, _⟩ := it_good _ v c.le hv
      have d1 := d_it _ v c.le
      rw [V]; unfold val; rw [if_pos g2]; simp only; rw [if_pos (has_of (by omega)), d1, e]
    · unfold val; rw [if_pos hv]; simp only; rw [if_neg h]; rfl
lemma bal_exp : ∀ (m : ℕ) (x : g.V × Fin 8), ra x = m → (bal g).exp x = val x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    rw [Grammar.exp_eq (bal g), ← val_eq]
    show (ru x.1 x.2).flatMap _ = _
    refine List.flatMap_congr fun c hc => ?_
    rcases c with a | u
    · rfl
    · exact ih _ (by have := ac x u hc; omega) u rfl
/-! ### Its size -/
lemma tr_len (l : List (α ⊕ g.V)) : (l.flatMap tr).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have : (tr c).length ≤ 1 := by
      rcases c with a | w
      · simp [tr]
      · unfold tr; simp only; split_ifs <;> simp
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
lemma sum_tz : ∑ v ∈ univ.filter (Good g), tz (d v) ≤ g.size := by
  refine le_trans ?_ card_good
  have : ∑ v ∈ univ.filter (Good g), tz (d v) = ((univ.filter (Good g)).sigma fun v => range (tz (d v))).card := by rw [card_sigma]; simp
  rw [this]
  have K : ∀ (v : g.V) (i : ℕ), i < tz (d v) → 2^i < d v ∧ tz (d v - 2^i) = i := fun v i hi => tz_sub (by
    rcases Nat.eq_zero_or_pos (d v) with h | h
    · rw [h] at hi; simp [tz] at hi
    · exact h) hi
  refine card_le_card_of_injOn (fun k => nx^[2^k.2] k.1) ?_ ?_
  · rintro ⟨v, i⟩ hk
    obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hk)
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (it_good _ v (K v i (mem_range.1 h2)).1.le (mem_filter.1 h1).2).1⟩)
  · rintro ⟨v, i⟩ hk ⟨v', i'⟩ hk' e
    have k1 := K v i (mem_range.1 (mem_sigma.1 (mem_coe.1 hk)).2); have k2 := K v' i' (mem_range.1 (mem_sigma.1 (mem_coe.1 hk')).2)
    have e : nx^[2^i] v = nx^[2^i'] v' := e
    have a := d_it _ v k1.1.le; have b := d_it _ v' k2.1.le
    rw [e, b] at a
    have : i = i' := by rw [← k1.2, ← k2.2, a]
    subst this
    rw [it_inj _ v v' k1.1.le k2.1.le e]
lemma ru_len {v : g.V} (hv : Good g v) : ∑ k, (ru v k).length ≤ 10 * (g.rhs v).length + 2 * tz (d v) := by
  have r1 := hv.rhs
  rw [Fin.sum_univ_eight]
  unfold ru; simp only [if_pos hv]
  by_cases h : Has v
  · simp only [if_pos h]
    have a := tr_len (pre v); have b := tr_len (post v)
    have c := congrArg List.length (split h); rw [List.length_append, List.length_cons] at c
    simp only [List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_reverse, List.length_range]; omega
  · simp only [if_neg h]
    have a := tr_len (g.rhs v)
    simp only [List.length_cons, List.length_nil]; omega
lemma bal_size : (bal g).size ≤ 12 * g.size := by
  have e : (bal g).size = ∑ v : g.V, ∑ k : Fin 8, (ru v k).length := by unfold Grammar.size; exact Fintype.sum_prod_type (fun x : g.V × Fin 8 => (ru x.1 x.2).length)
  have z : ∑ v : g.V, ∑ k : Fin 8, (ru v k).length = ∑ v ∈ univ.filter (Good g), ∑ k : Fin 8, (ru v k).length := by
    symm; refine sum_subset (filter_subset _ _) fun v _ hv => ?_
    have : ¬ Good g v := fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)
    unfold ru; simp [if_neg this]
  rw [e, z]
  refine (sum_le_sum fun v hv => ru_len (mem_filter.1 hv).2).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have a : ∑ v ∈ univ.filter (Good g), (g.rhs v).length ≤ g.size := sum_le_sum_of_subset (filter_subset _ _)
  have b := sum_tz (g := g)
  exact (Nat.add_le_add (Nat.mul_le_mul_left 10 a) (Nat.mul_le_mul_left 2 b)).trans (by omega)
/-- **Balancing.** Every straight-line grammar of size `m` for a word of length `n ≥ 1` has an equivalent one of size at most `12 m`, with ranks of order `log n · log m`. -/
theorem balance (h0 : g.exp g.start ≠ []) : (bal g).exp (bal g).start = g.exp g.start ∧ (bal g).size ≤ 12 * g.size ∧
    ∀ x, (bal g).rk x < (2 * Nat.log 2 g.size + 6) * (2 * Nat.log 2 ((g.exp g.start).length + 1) + 1) := by
  have gs : Good g g.start := ⟨⟨0, Grammar.At.root⟩, h0⟩
  refine ⟨?_, bal_size, fun x => ?_⟩
  · rw [show (bal g).start = (g.start, 0) from rfl, bal_exp _ _ rfl]; unfold val; rw [if_pos gs]
  · show ra x < _
    unfold ra; split_ifs with h
    · have a := (lev_le h x.2).2; have b := Nat.mul_le_mul_left (2 * Nat.log 2 g.size + 6) (ph_le h)
      rw [Nat.mul_add, mul_one]; omega
    · positivity
end RP.Bal
