import Grammar.Pieces
import Grammar.Count

/-! # A grammar for `T` pays for `W` at every level -/

namespace Grammar.Low

variable {r : ℕ} (D : Two r)

/-- the types of the tiles `A, …, B-1` of level `i` -/
noncomputable def tl (H i A B : ℕ) : List Bool := (List.range (B - A)).map fun t => D.E (H - i) false (A + t)

/-- the first tile that starts at or after `s` -/
def cl (p s : ℕ) : ℕ := (s + p - 1) / p

variable {D}

theorem cl_spec {p : ℕ} (hp : 0 < p) (s : ℕ) : s ≤ cl p s * p ∧ cl p s * p < s + p := by
  unfold cl
  have h1 := Nat.lt_div_mul_add (a := s + p - 1) hp
  have h2 := Nat.div_mul_le_self (s + p - 1) p
  omega

theorem fl_spec {p : ℕ} (hp : 0 < p) (s : ℕ) : s / p * p ≤ s ∧ s < s / p * p + p :=
  ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hp⟩

theorem tl_split {H i A B C : ℕ} (h : A ≤ C) (h' : C ≤ B) :
    tl D H i A B = tl D H i A C ++ tl D H i C B := by
  unfold tl
  rw [show B - A = (C - A) + (B - C) by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp]; congr 1; omega

theorem tl_nil {H i A B : ℕ} (h : B ≤ A) : tl D H i A B = [] := by
  unfold tl; rw [show B - A = 0 by omega]; rfl

/-- the string `u` stands at offset `s` of the copy -/
def Loc {α : Type} (cp : ℕ → α) (N : ℕ) (u : List α) (s : ℕ) : Prop :=
  s + u.length ≤ N ∧ ∀ o, o < u.length → u[o]? = some (cp (s + o))

theorem Loc.append {α : Type} {cp : ℕ → α} {N : ℕ} {a b : List α} {s : ℕ} (h : Loc cp N (a ++ b) s) :
    Loc cp N a s ∧ Loc cp N b (s + a.length) := by
  obtain ⟨h1, h2⟩ := h
  rw [List.length_append] at h1 h2
  refine ⟨⟨by omega, fun o ho => ?_⟩, by omega, fun o ho => ?_⟩
  · have := h2 o (by omega); rwa [List.getElem?_append_left ho] at this
  · have := h2 (a.length + o) (by omega)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at this
    rw [this, add_assoc]

theorem Loc.sub {α : Type} {cp : ℕ → α} {N : ℕ} {u v : List α} {s : ℕ} (h : Loc cp N v s)
    (hu : u <:+: v) : ∃ s', Loc cp N u s' := by
  obtain ⟨a, b, rfl⟩ := hu
  exact ⟨_, h.append.1.append.2⟩

/-- the types of the complete tiles do not depend on the occurrence -/
theorem tl_eq {α : Type} {lt : Bool → α} (hlt : Function.Injective lt) {H i N : ℕ} (hi : i ≤ H)
    {u : List α} {s s' : ℕ} (h : Loc (fun o => lt (D.E H false o)) N u s)
    (h' : Loc (fun o => lt (D.E H false o)) N u s') (hL : 3 * Mm r ^ i ≤ u.length) :
    tl D H i (cl (Mm r ^ i) s) ((s + u.length) / Mm r ^ i) =
      tl D H i (cl (Mm r ^ i) s') ((s' + u.length) / Mm r ^ i) := by
  have he : ∀ o, o < u.length → D.E H false (s + o) = D.E H false (s' + o) := fun o ho =>
    hlt (Option.some.inj ((h.2 o ho).symm.trans (h'.2 o ho)))
  have ha := align i hi hL he
  have hp : 0 < Mm r ^ i := pow_pos Mm_pos _
  set p := Mm r ^ i with hpd
  obtain ⟨a, o, ho, rfl⟩ : ∃ a o, o < p ∧ s = a * p + o :=
    ⟨s / p, s % p, Nat.mod_lt _ hp, by rw [mul_comm]; exact (Nat.div_add_mod s p).symm⟩
  obtain ⟨a', rfl⟩ : ∃ a', s' = a' * p + o := by
    refine ⟨s' / p, ?_⟩
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ho] at ha
    rw [ha, mul_comm]; exact (Nat.div_add_mod s' p).symm
  have e1 : ∀ b, cl p (b * p + o) = b + cl p o := fun b => by
    unfold cl
    rw [show b * p + o + p - 1 = b * p + (o + p - 1) by omega, mul_comm, Nat.mul_add_div hp]
  have e2 : ∀ b, (b * p + o + u.length) / p = b + (o + u.length) / p := fun b => by
    rw [add_assoc, mul_comm, Nat.mul_add_div hp]
  rw [e1, e1, e2, e2]
  unfold tl
  rw [show a + (o + u.length) / p - (a + cl p o) = (o + u.length) / p - cl p o by omega,
    show a' + (o + u.length) / p - (a' + cl p o) = (o + u.length) / p - cl p o by omega]
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.1 ht
  have c1 := (cl_spec hp o).1
  have c2 := (fl_spec hp (o + u.length)).1
  have c3 : (cl p o + t + 1) * p ≤ (o + u.length) / p * p := Nat.mul_le_mul_right _ (by omega)
  refine E_inj (D := D) i fun z hz => ?_
  rw [← E_split (H - i) false i hz, ← E_split (H - i) false i hz, Nat.sub_add_cancel hi]
  have c4 : (cl p o + t + 1) * p = cl p o * p + t * p + p := by ring
  have f1 : (a + cl p o + t) * Mm r ^ i + z = a * p + o + (cl p o * p - o + t * p + z) := by
    rw [← hpd]
    have : (a + cl p o + t) * p = a * p + cl p o * p + t * p := by ring
    omega
  have f2 : (a' + cl p o + t) * Mm r ^ i + z = a' * p + o + (cl p o * p - o + t * p + z) := by
    rw [← hpd]
    have : (a' + cl p o + t) * p = a' * p + cl p o * p + t * p := by ring
    omega
  rw [f1, f2]
  exact he _ (by omega)

/-- a word made of at most `k` words of `S`; no part is allowed too -/
def Q (S : Set (List Bool)) (k : ℝ) (w : List Bool) : Prop :=
  ∃ parts : List (List Bool), (∀ q ∈ parts, q ∈ S) ∧ parts.flatten = w ∧ (parts.length : ℝ) ≤ k

theorem Q.append {S : Set (List Bool)} {k k' : ℝ} {w w' : List Bool} (h : Q S k w) (h' : Q S k' w') :
    Q S (k + k') (w ++ w') := by
  obtain ⟨p, h1, h2, h3⟩ := h
  obtain ⟨p', h1', h2', h3'⟩ := h'
  refine ⟨p ++ p', fun q hq => ?_, by simp [h2, h2'], by simp; linarith⟩
  rcases List.mem_append.1 hq with hq | hq
  exacts [h1 q hq, h1' q hq]

theorem Q.mono {S : Set (List Bool)} {k k' : ℝ} {w : List Bool} (h : Q S k w) (hk : k ≤ k') :
    Q S k' w := by obtain ⟨p, h1, h2, h3⟩ := h; exact ⟨p, h1, h2, h3.trans hk⟩

theorem Q.nonneg {S : Set (List Bool)} {k : ℝ} {w : List Bool} (h : Q S k w) : 0 ≤ k := by
  obtain ⟨p, -, -, h3⟩ := h; exact le_trans (by positivity) h3

theorem flat_single {β : Type} (l : List β) : (l.map fun x => [x]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem Q.single {S : Set (List Bool)} (hS : ∀ c, [c] ∈ S) (H i A B : ℕ) :
    Q S ((B - A : ℕ) : ℝ) (tl D H i A B) := by
  refine ⟨(tl D H i A B).map fun x => [x], fun q hq => ?_, flat_single _, by simp [tl]⟩
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hq; exact hS c

/-- the cost of a string at a level -/
noncomputable def fp {α : Type} (p : ℕ) (q : List α) : ℝ := min 3 ((q.length : ℝ) / p)

theorem fp_nonneg {α : Type} (p : ℕ) (q : List α) : 0 ≤ fp p q := le_min (by norm_num) (by positivity)

noncomputable def th (p s : ℕ) : ℝ := cl p s - (s:ℝ) / p

theorem th_bounds {p : ℕ} (hp : 0 < p) (s : ℕ) : 0 ≤ th p s ∧ th p s < 1 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  obtain ⟨h1, h2⟩ := cl_spec hp s
  have h1' : (s:ℝ) ≤ cl p s * p := by exact_mod_cast h1
  have h2' : (cl p s:ℝ) * p < s + p := by exact_mod_cast h2
  unfold th
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp']; exact h1'
  · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hp']; linarith

/-- the parts of a product of pieces -/
theorem join {α : Type} {cp : ℕ → α} {H i N : ℕ} {S : Set (List Bool)} (hS : ∀ c, [c] ∈ S) :
    ∀ (ps : List (List α)) (s : ℕ), Loc cp N ps.flatten s →
      (∀ q ∈ ps, ∀ s₀, Loc cp N q s₀ → 3 * Mm r ^ i ≤ q.length →
        tl D H i (cl (Mm r ^ i) s₀) ((s₀ + q.length) / Mm r ^ i) ∈ S) →
      Q S ((ps.map (fp (Mm r ^ i))).sum + th (Mm r ^ i) (s + ps.flatten.length) - th (Mm r ^ i) s)
        (tl D H i (cl (Mm r ^ i) s) ((s + ps.flatten.length) / Mm r ^ i)) := by
  have hp : 0 < Mm r ^ i := pow_pos Mm_pos _
  set p := Mm r ^ i
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  intro ps
  induction ps with
  | nil =>
    intro s _ _
    refine ⟨[], by simp, ?_, by simp⟩
    rw [tl_nil]; · rfl
    have h1 := (cl_spec hp s).1
    have h2 := (fl_spec hp s).1
    exact Nat.le_of_mul_le_mul_right (by simpa using h2.trans h1) hp
  | cons q ps ih =>
    intro s hl hq
    rw [List.flatten_cons] at hl ⊢
    obtain ⟨l1, l2⟩ := hl.append
    have h1 := ih (s + q.length) l2 fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')
    rw [List.length_append, List.map_cons, List.sum_cons, ← add_assoc]
    set s' := s + q.length with hs'
    set e := s' + ps.flatten.length with he
    set F := (ps.map (fp p)).sum
    have hk0 := h1.nonneg
    obtain ⟨t1, t2⟩ := th_bounds hp s
    obtain ⟨t3, t4⟩ := th_bounds hp s'
    obtain ⟨a1, a2⟩ := cl_spec hp s
    obtain ⟨b1, b2⟩ := cl_spec hp s'
    obtain ⟨c1, c2⟩ := fl_spec hp s'
    have hee : s' / p ≤ e / p := Nat.div_le_div_right (by omega)
    by_cases hlong : 3 * p ≤ q.length
    · have hfp : fp p q = 3 := min_eq_left (by
        rw [le_div_iff₀ hp']; exact_mod_cast hlong)
      have k1 : cl p s ≤ s' / p := by
        by_contra hcon
        have := Nat.mul_le_mul_right p (show s' / p + 1 ≤ cl p s by omega)
        rw [Nat.succ_mul] at this; omega
      have k2 : s' / p ≤ cl p s' := Nat.le_of_mul_le_mul_right (c1.trans b1) hp
      have k3 : cl p s' ≤ s' / p + 1 := by
        by_contra hcon
        have := Nat.mul_le_mul_right p (show s' / p + 2 ≤ cl p s' by omega)
        rw [add_mul] at this; omega
      rw [tl_split k1 hee, hfp]
      have h9 := hq q List.mem_cons_self s l1 hlong
      rw [← hs'] at h9
      have p1 : Q S 1 (tl D H i (cl p s) (s' / p)) := ⟨[_], by simpa using h9, by simp, by simp⟩
      by_cases k4 : cl p s' ≤ e / p
      · rw [tl_split k2 k4]
        have p2 := Q.single (D := D) hS H i (s' / p) (cl p s')
        have p3 : ((cl p s' - s' / p : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : cl p s' - s' / p ≤ 1)
        exact (p1.append (p2.append h1)).mono (by linarith)
      · rw [tl_nil (A := s' / p) (by omega), List.append_nil]
        exact p1.mono (by linarith)
    · have hfp : fp p q = q.length / p := min_eq_right (by
        rw [div_le_iff₀ hp']; exact_mod_cast (not_le.1 hlong).le)
      have k1 : cl p s ≤ cl p s' := by
        unfold cl; exact Nat.div_le_div_right (by omega)
      have e1 : fp p q + th p s' - th p s = ((cl p s' - cl p s : ℕ) : ℝ) := by
        rw [hfp, Nat.cast_sub k1]; unfold th; rw [hs']; push_cast; field_simp; ring
      by_cases k4 : cl p s' ≤ e / p
      · rw [tl_split k1 k4]
        exact ((Q.single hS H i _ _).append h1).mono (by linarith)
      · refine (Q.single hS H i _ _).mono ?_
        have : ((e / p - cl p s : ℕ) : ℝ) ≤ ((cl p s' - cl p s : ℕ) : ℝ) := by
          exact_mod_cast (by omega : e / p - cl p s ≤ cl p s' - cl p s)
        linarith

theorem fp_sum {α : Type} {p : ℕ} (ps : List (List α)) (h : 3 * p ≤ ps.flatten.length) (hp : 0 < p) :
    3 ≤ (ps.map (fp p)).sum := by
  have key : ∀ ps : List (List α), min 3 ((ps.flatten.length : ℝ) / p) ≤ (ps.map (fp p)).sum := by
    intro ps
    induction ps with
    | nil => simp
    | cons q ps ih =>
      rw [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]
      push_cast
      rw [add_div]
      have h1 : (0:ℝ) ≤ (q.length:ℝ) / p := by positivity
      have h2 : (0:ℝ) ≤ (ps.flatten.length:ℝ) / p := by positivity
      unfold fp at ih ⊢
      rcases min_choice 3 ((q.length:ℝ) / p) with h3 | h3 <;>
      rcases min_choice 3 ((ps.flatten.length:ℝ) / p) with h4 | h4 <;>
      rw [h3] <;> rw [h4] at ih
      · linarith [min_le_left 3 ((q.length:ℝ) / p + (ps.flatten.length:ℝ) / p)]
      · linarith [min_le_left 3 ((q.length:ℝ) / p + (ps.flatten.length:ℝ) / p)]
      · linarith [min_le_left 3 ((q.length:ℝ) / p + (ps.flatten.length:ℝ) / p)]
      · linarith [min_le_right 3 ((q.length:ℝ) / p + (ps.flatten.length:ℝ) / p)]
  refine le_trans (le_of_eq (min_eq_left ?_).symm) (key ps)
  rw [le_div_iff₀ (by exact_mod_cast hp)]; exact_mod_cast h

theorem E_zero (h : ℕ) : D.E h false 0 = false := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have := E_block (D := D) h false (j := 0) (o := 0) Mm_pos
    rw [Nat.zero_mul, Nat.zero_add, ih] at this
    rw [this]; by_contra hc
    have := w_low (Bool.not_eq_false _ ▸ hc : D.w false 0 = true); omega

variable (D)

/-- the strings that occur in one copy and are not longer than a coarse tile -/
def Gd {α : Type} (lt : Bool → α) (H i : ℕ) (u : List α) : Prop :=
  (∃ s, Loc (fun o => lt (D.E H false o)) (Mm r ^ H) u s) ∧ u.length ≤ Mm r ^ (i + 1)

variable {D}

theorem level {α : Type} {lt : Bool → α} (hlt : Function.Injective lt) {G : Gram α} (hG : WF G)
    {Z : List α} (hZ : (values G).getLast? = some Z) {H i : ℕ} (hi : i < H)
    (hcp : ((List.range (Mm r ^ H)).map fun o => lt (D.E H false o)) <:+: Z) :
    (smallest (str r (D.X false)) : ℝ) ≤ 4 * rcost G (Gd D lt H i) (fp (Mm r ^ i)) G := by
  have hp : 0 < Mm r ^ i := pow_pos Mm_pos _
  have hM := Mm_big D
  have hMp : Mm r ^ (i + 1) = Mm r * Mm r ^ i := pow_succ' _ _
  have hP : ∀ u v, Gd D lt H i v → u <:+: v → Gd D lt H i u := fun u v ⟨⟨s, h1⟩, h2⟩ h =>
    ⟨h1.sub h, h.length_le.trans h2⟩
  have hf : ∀ q : List α, 0 ≤ fp (Mm r ^ i) q := fp_nonneg _
  set P := Gd D lt H i
  set p := Mm r ^ i
  let cp : ℕ → α := fun o => lt (D.E H false o)
  let S : ℕ → Set (List Bool) := fun n => {w | (∃ a, w = [a]) ∨ ∃ j, j < n ∧ ∃ v s,
    (values G)[j]? = some v ∧ Loc cp (Mm r ^ H) v s ∧ 3 * p ≤ v.length ∧ v.length ≤ Mm r ^ (i + 1) ∧
      w = tl D H i (cl p s) ((s + v.length) / p)}
  have main : ∀ n, n ≤ G.length → ∃ c : ℕ, (c:ℝ) ≤ 2 * rcost G P (fp p) (G.take n) ∧ Avail c (S n) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨0, by simp [rcost], avail_letters.mono le_rfl ?_⟩
      rintro w (h | ⟨j, hj, -⟩)
      exacts [h, absurd hj (by omega)]
    | succ n ih =>
      intro hn
      obtain ⟨c, hc, hav⟩ := ih (by omega)
      have hr : G[n]? = some G[n] := List.getElem?_eq_getElem hn
      set r' := G[n]
      have hv := val_eq hG hr
      set v := r'.flatMap (symbol (values G)) with hvd
      rw [rcost_succ hr]
      have hnn := sum_phi_nonneg (G := G) (P := P) hf r'
      by_cases hgood : (∃ s, Loc cp (Mm r ^ H) v s) ∧ 3 * p ≤ v.length ∧ v.length ≤ Mm r ^ (i + 1)
      swap
      · refine ⟨c, by linarith, hav.mono le_rfl ?_⟩
        rintro w (h | ⟨j, hj, v', s, h1, h2, h3, h4, h5⟩)
        · exact Or.inl h
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact Or.inr ⟨j, hj, v', s, h1, h2, h3, h4, h5⟩
          · rw [hv] at h1; obtain rfl : v' = v := (Option.some.inj h1).symm; exact absurd ⟨⟨s, h2⟩, h3, h4⟩ hgood
      obtain ⟨⟨s, hs⟩, h3p, hlen⟩ := hgood
      have hPv : P v := ⟨⟨s, hs⟩, hlen⟩
      have hflat : (r'.map (symbol (values G))).flatten = v := by rw [hvd, List.flatMap_def]
      have hj := join (D := D) (H := H) (i := i) (S := S n) (fun c => Or.inl ⟨c, rfl⟩)
        (r'.map (symbol (values G))) s (by rw [hflat]; exact hs) (by
          intro q hq s₀ h1 h2
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
          rcases e with a | j
          · simp [symbol] at h2; omega
          · have hjn := (hG n r' hr).2 j he
            have h4 : (values G)[j]? = some (symbol (values G) (.inr j)) := by
              have : j < (values G).length := by rw [values_length]; omega
              simp [symbol, List.getD_eq_getElem?_getD, this]
            refine Or.inr ⟨j, hjn, _, s₀, h4, h1, h2, ?_, rfl⟩
            exact (mem_infix (g := symbol (values G)) he).length_le.trans hlen)
      rw [hflat] at hj
      obtain ⟨parts, p1, p2, p3⟩ := hj
      have hcost : ((r'.map (symbol (values G))).map (fp p)).sum = (r'.map (phi G P (fp p))).sum := by
        rw [List.map_map]; congr 1
        exact List.map_congr_left fun e he => by
          simp [phi, hP _ _ hPv (mem_infix (g := symbol (values G)) he)]
      have h3 := fp_sum (r'.map (symbol (values G))) (by rw [hflat]; exact h3p) hp
      rw [hcost] at p3 h3
      have t1 := (th_bounds hp s).1
      have t2 := (th_bounds hp (s + v.length)).2
      have hne : parts ≠ [] := by
        rintro rfl
        have h4 : 0 = (s + v.length) / p - cl p s := by
          have := congrArg List.length p2
          rwa [tl, List.length_map, List.length_range] at this
        have h5 := (cl_spec hp s).2
        have h6 := (fl_spec hp (s + v.length)).2
        have := Nat.mul_le_mul_right p (show (s + v.length) / p ≤ cl p s by omega)
        omega
      refine ⟨c + parts.length, by push_cast; linarith, (hav.add parts hne p1).mono le_rfl ?_⟩
      rintro w (h | ⟨j, hj, v', s', h1, h2, h3, h4, h5⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact Or.inr (Or.inr ⟨j, hj, v', s', h1, h2, h3, h4, h5⟩)
        · left
          rw [hv] at h1; obtain rfl : v' = v := (Option.some.inj h1).symm
          rw [h5, p2]
          exact tl_eq hlt hi.le h2 hs h3
  obtain ⟨c, hc, hav⟩ := main G.length le_rfl
  rw [List.take_length] at hc
  -- the first coarse tile of the copy
  have hMH : Mm r ^ (i + 1) ≤ Mm r ^ H := Nat.pow_le_pow_right Mm_pos hi
  let u : List α := (List.range (Mm r ^ (i + 1))).map cp
  have hul : u.length = Mm r ^ (i + 1) := by simp [u]
  have huZ : u <:+: Z := by
    refine List.IsInfix.trans ?_ hcp
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hMH
    rw [hd, List.range_add, List.map_append]
    exact (List.prefix_append _ _).isInfix
  have hu0 : Loc cp (Mm r ^ H) u 0 := ⟨by omega, fun o ho => by
    rw [hul] at ho; simp [u, ho]⟩
  have hune : u ≠ [] := List.ne_nil_of_length_pos (by rw [hul]; exact pow_pos Mm_pos _)
  obtain ⟨ps, q1, q2, q3⟩ : Pcs G (fp p) u (2 * rcost G P (fp p) G) := by
    have hlast : (values G)[G.length - 1]? = some Z := by
      rw [← values_length G, ← List.getLast?_eq_getElem?]; exact hZ
    have hpos : G.length - 1 < G.length := by
      have := (List.getElem?_eq_some_iff.1 hlast).1; rwa [values_length] at this
    have hr := List.getElem?_eq_getElem hpos
    have h1 := val_eq hG hr
    rw [hlast] at h1
    have h2 := infix_pcs hG hP hf (G.length - 1) _ hr u hune ⟨⟨0, hu0⟩, hul.le⟩
      (by rw [← Option.some.inj h1]; exact huZ)
    rwa [show G.length - 1 + 1 = G.length by omega, List.take_length] at h2
  have hj := join (D := D) (H := H) (i := i) (S := S G.length) (fun c => Or.inl ⟨c, rfl⟩) ps 0
    (by rw [q1]; exact hu0) (by
      intro q hq s₀ h1 h2
      obtain ⟨e, rfl⟩ := q2 q hq
      rcases e with a | j
      · simp [symbol] at h2; omega
      · by_cases hj : j < (values G).length
        · have h4 : (values G)[j]? = some (symbol (values G) (.inr j)) := by
            simp [symbol, List.getD_eq_getElem?_getD, hj]
          refine Or.inr ⟨j, by rwa [values_length] at hj, _, s₀, h4, h1, h2, ?_, rfl⟩
          rw [← hul, ← q1]
          obtain ⟨a, b, rfl⟩ := List.append_of_mem hq
          simp; omega
        · simp [symbol, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hj)] at h2
          omega)
  rw [q1, hul, zero_add] at hj
  have e0 : cl p 0 = 0 := by unfold cl; exact Nat.div_eq_of_lt (by omega)
  have e1 : Mm r ^ (i + 1) / p = Mm r := by rw [hMp]; exact Nat.mul_div_cancel _ hp
  have e2 : cl p (Mm r ^ (i + 1)) = Mm r := by
    unfold cl; rw [hMp, Nat.add_sub_assoc hp, mul_comm, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (by omega), add_zero]
  have e3 : th p 0 = 0 := by unfold th; rw [e0]; simp
  have e4 : th p (Mm r ^ (i + 1)) = 0 := by
    have : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold th; rw [e2, hMp]; push_cast; field_simp; ring
  have e5 : tl D H i 0 (Mm r) = str r (D.X false) := by
    unfold tl str
    refine List.map_congr_left fun t ht => ?_
    have ht : t < Mm r := by simpa using ht
    obtain ⟨h, hh⟩ : ∃ h, H - i = h + 1 := ⟨H - i - 1, by omega⟩
    have := E_block (D := D) h false (j := 0) ht
    rw [Nat.zero_mul, E_zero] at this
    rw [hh, this]; rfl
  rw [e0, e1, e3, e4, e5] at hj
  obtain ⟨parts, p1, p2, p3⟩ := hj
  have hne : parts ≠ [] := by
    rintro rfl
    have := congrArg List.length p2
    simp [str] at this; omega
  obtain ⟨G', g1, g2, -, g4⟩ := hav.rule parts hne p1
  rw [p2] at g4
  have h1 : smallest (str r (D.X false)) ≤ size G' := Nat.sInf_le ⟨G', ⟨g1, g4⟩, rfl⟩
  have h2 : (smallest (str r (D.X false)) : ℝ) ≤ c + parts.length := by exact_mod_cast h1.trans g2
  linarith

end Grammar.Low
