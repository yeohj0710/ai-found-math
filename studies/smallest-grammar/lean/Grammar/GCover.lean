import Grammar.Avail

/-! # Covers from a grammar (Lemma 2.1) -/

open Classical Finset

namespace Grammar

variable {α : Type}

/-- after removing fewer than `s` letters at both ends, `y` is empty or occurs in a listed string -/
def Pc (I : Finset (List α)) (s : ℕ) (y : List α) : Prop :=
  ∃ y₁ z y₂, y = y₁ ++ z ++ y₂ ∧ y₁.length < s ∧ y₂.length < s ∧ (z = [] ∨ ∃ x ∈ I, z <:+: x)

/-- an `(s, m)`-cover -/
def Covers (T : List α) (s m : ℕ) (I : Finset (List α)) : Prop :=
  (∀ x ∈ I, x <:+: T ∧ x.length ≤ 2 * m) ∧
    ∀ y, y <:+: T → y.length ≤ m → ∃ y₁ y₂, y = y₁ ++ y₂ ∧ Pc I s y₁ ∧ Pc I s y₂

theorem Pc.mono {I I' : Finset (List α)} {s : ℕ} {y : List α} (h : Pc I s y) (hI : I ⊆ I') : Pc I' s y := by
  obtain ⟨a, z, b, h1, h2, h3, h4⟩ := h
  exact ⟨a, z, b, h1, h2, h3, h4.imp_right fun ⟨x, h5, h6⟩ => ⟨x, hI h5, h6⟩⟩

theorem Pc.small {I : Finset (List α)} {s : ℕ} {y : List α} (h : y.length < s) : Pc I s y :=
  ⟨y, [], [], by simp, h, by simp; omega, Or.inl rfl⟩

theorem Pc.in_ {I : Finset (List α)} {s : ℕ} (hs : 0 < s) {x y : List α} (h : x ∈ I) (hy : y <:+: x) : Pc I s y :=
  ⟨[], y, [], by simp, by simpa using hs, by simpa using hs, Or.inr ⟨x, h, hy⟩⟩

theorem drop_split {w u v : List α} (h : w = u ++ v) : w.drop u.length = v := by rw [h, List.drop_left]

/-- a family of strings closed under a fixed splitting `sp` -/
structure Closed (V : Finset (List α)) (sp : List α → List α × List α) : Prop where
  split : ∀ w ∈ V, 2 ≤ w.length → w = (sp w).1 ++ (sp w).2 ∧ (sp w).1 ∈ V ∧ (sp w).2 ∈ V ∧
    (sp w).1 ≠ [] ∧ (sp w).2 ≠ []

variable {V : Finset (List α)} {sp : List α → List α × List α}

theorem Closed.len (h : Closed V sp) {w : List α} (hw : w ∈ V) (h2 : 2 ≤ w.length) :
    (sp w).1.length + (sp w).2.length = w.length ∧ 0 < (sp w).1.length ∧ 0 < (sp w).2.length := by
  obtain ⟨h1, -, -, h4, h5⟩ := h.split w hw h2
  have := congrArg List.length h1
  rw [List.length_append] at this
  exact ⟨this.symm, List.length_pos_iff.2 h4, List.length_pos_iff.2 h5⟩

/-- for long prefixes: `none` at a sink, otherwise the next vertex and the number of letters before it -/
noncomputable def nx (sp : List α → List α × List α) (m : ℕ) (w : List α) : Option (List α × ℕ) :=
  if m < (sp w).1.length then some ((sp w).1, 0)
  else if m < (sp w).2.length then some ((sp w).2, (sp w).1.length) else none

/-- distance to the sink -/
noncomputable def dst (sp : List α → List α × List α) (m : ℕ) : ℕ → List α → ℕ
  | 0, _ => 0
  | k + 1, w => match nx sp m w with
    | none => 0
    | some (v, e) => dst sp m k v + e

/-- the marked vertices for the phase `c` -/
noncomputable def mk (V : Finset (List α)) (sp : List α → List α × List α) (s m c : ℕ) : Finset (List α) :=
  V.filter fun w => m < w.length ∧ ∃ v e, nx sp m w = some (v, e) ∧
    (dst sp m v.length v + c) / s < (dst sp m v.length v + e + c) / s

noncomputable def sinks (V : Finset (List α)) (sp : List α → List α × List α) (m : ℕ) : Finset (List α) :=
  V.filter fun w => m < w.length ∧ nx sp m w = none

theorem nx_some (h : Closed V sp) {m : ℕ} (hm : 1 ≤ m) {w v : List α} {e : ℕ} (hw : w ∈ V) (hl : m < w.length)
    (hx : nx sp m w = some (v, e)) : v ∈ V ∧ m < v.length ∧ v.length < w.length ∧ e ≤ m ∧
      (e = 0 ∨ e = (sp w).1.length) ∧ (w.drop e).take m = v.take m := by
  obtain ⟨l1, l2, l3⟩ := h.len hw (by omega)
  obtain ⟨h1, h2, h3, -, -⟩ := h.split w hw (by omega)
  unfold nx at hx
  split_ifs at hx with a b
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
    refine ⟨h2, a, by omega, by omega, Or.inl rfl, ?_⟩
    rw [List.drop_zero]
    conv_lhs => rw [h1]
    exact List.take_append_of_le_length a.le
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
    refine ⟨h3, b, by omega, by omega, Or.inr rfl, ?_⟩
    rw [drop_split h1]

/-- fuel does not matter -/
theorem dst_fuel (h : Closed V sp) {m : ℕ} (hm : 1 ≤ m) : ∀ (k : ℕ) (w : List α), w ∈ V → m < w.length →
    w.length ≤ k → dst sp m k w = dst sp m w.length w := by
  intro k
  induction k with
  | zero => intro w _ h1 h2; omega
  | succ k ih =>
    intro w hw h1 h2
    obtain ⟨l, hl⟩ : ∃ l, w.length = l + 1 := ⟨w.length - 1, by omega⟩
    rw [hl]
    simp only [dst]
    rcases hx : nx sp m w with _ | ⟨v, e⟩
    · rfl
    · obtain ⟨a1, a2, a3, -⟩ := nx_some h hm hw h1 hx
      have b1 := ih v a1 a2 (by omega)
      have b2 : dst sp m l v = dst sp m v.length v := by
        rcases Nat.lt_or_ge l (k + 1) with h3 | h3
        · rcases Nat.lt_or_ge l k with h4 | h4
          · -- use the statement for `l` through monotonicity of the fuel
            have gen : ∀ (d : ℕ) (v : List α), v ∈ V → m < v.length → v.length ≤ d →
                dst sp m (d + 1) v = dst sp m d v := by
              intro d
              induction d with
              | zero => intro v _ h1 h2; omega
              | succ d ihd =>
                intro v hv h1 h2
                rw [dst, dst]
                rcases hx' : nx sp m v with _ | ⟨v', e'⟩
                · rfl
                · obtain ⟨c1, c2, c3, -⟩ := nx_some h hm hv h1 hx'
                  simp only
                  rw [ihd v' c1 c2 (by omega)]
            have gen' : ∀ j, dst sp m (l + j) v = dst sp m l v := by
              intro j
              induction j with
              | zero => rfl
              | succ j ihj => rw [← add_assoc, gen (l + j) v a1 a2 (by omega), ihj]
            rw [← b1, ← gen' (k - l)]; congr 1; omega
          · obtain rfl : l = k := by omega
            exact b1
        · omega
      simp only [b1, b2]

theorem dst_next (h : Closed V sp) {m : ℕ} (hm : 1 ≤ m) {w v : List α} {e : ℕ} (hw : w ∈ V) (hl : m < w.length)
    (hx : nx sp m w = some (v, e)) : dst sp m w.length w = dst sp m v.length v + e := by
  obtain ⟨a1, a2, a3, -⟩ := nx_some h hm hw hl hx
  obtain ⟨l, hl'⟩ : ∃ l, w.length = l + 1 := ⟨w.length - 1, by omega⟩
  rw [hl']; simp only [dst, hx]
  rw [dst_fuel h hm l v a1 a2 (by omega)]

/-- every long vertex reaches a listed one after fewer than `s` letters -/
theorem reach (h : Closed V sp) {s m c : ℕ} (hs : 0 < s) (hm : 1 ≤ m) : ∀ (k : ℕ) (w : List α), w.length ≤ k →
    w ∈ V → m < w.length → ∃ x ∈ mk V sp s m c ∪ sinks V sp m, ∃ e, e + dst sp m x.length x = dst sp m w.length w ∧
      (dst sp m x.length x + c) / s = (dst sp m w.length w + c) / s ∧ (w.drop e).take m = x.take m := by
  intro k
  induction k with
  | zero => intro w h1 _ h2; omega
  | succ k ih =>
    intro w hk hw hl
    rcases hx : nx sp m w with _ | ⟨v, e⟩
    · exact ⟨w, mem_union_right _ (mem_filter.2 ⟨hw, hl, hx⟩), 0, by omega, rfl, rfl⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := nx_some h hm hw hl hx
      have hd := dst_next h hm hw hl hx
      by_cases hmk : (dst sp m v.length v + c) / s < (dst sp m v.length v + e + c) / s
      · exact ⟨w, mem_union_left _ (mem_filter.2 ⟨hw, hl, v, e, hx, hmk⟩), 0, by omega, rfl, rfl⟩
      · obtain ⟨x, b1, e', b2, b3, b4⟩ := ih v (by omega) a1 a2
        have hle : (dst sp m v.length v + c) / s ≤ (dst sp m v.length v + e + c) / s :=
          Nat.div_le_div_right (by omega)
        refine ⟨x, b1, e + e', by omega, by rw [b3, hd]; omega, ?_⟩
        have hxl : m < x.length := by
          rcases mem_union.1 b1 with h | h
          · exact (mem_filter.1 h).2.1
          · exact (mem_filter.1 h).2.1
        -- the first `m` letters after `e + e'`
        have f1 : m ≤ v.length - e' := by
          have := congrArg List.length b4
          simp only [List.length_take, List.length_drop] at this; omega
        rw [← b4, ← List.drop_drop]
        rcases a5 with rfl | h5
        · -- `v` is a prefix of `w`
          have hp : v <+: w := by
            unfold nx at hx
            split_ifs at hx with a b
            · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hx)
              exact ⟨_, (h.split w hw (by omega)).1.symm⟩
            · obtain ⟨rfl, h6⟩ := Prod.mk.inj (Option.some.inj hx)
              have := (h.len hw (by omega)).2.1; omega
          obtain ⟨t, rfl⟩ := hp
          rw [List.drop_zero, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
        · have hv : w.drop e = v := by
            unfold nx at hx
            split_ifs at hx with a b
            · obtain ⟨-, h6⟩ := Prod.mk.inj (Option.some.inj hx)
              have := (h.len hw (by omega)).2.1; omega
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
              exact drop_split (h.split w hw (by omega)).1
          rw [hv]

/-- prefixes of long vertices -/
theorem prefix_pc (h : Closed V sp) {s m c : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {w y : List α} (hw : w ∈ V)
    (hl : m < w.length) (hy : y <+: w) (hym : y.length ≤ m) :
    Pc ((mk V sp s m c ∪ sinks V sp m).image fun x => x.take m) s y := by
  obtain ⟨x, h1, e, h2, h3, h4⟩ := reach h hs hm (c := c) w.length w le_rfl hw hl
  have he : e < s := by
    by_contra hcon
    have : (dst sp m x.length x + c + s) / s ≤ (dst sp m w.length w + c) / s := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ hs] at this; omega
  refine ⟨y.take e, y.drop e, [], by simp, by simp; omega, by simpa using hs, Or.inr ⟨_, mem_image_of_mem _ h1, ?_⟩⟩
  rw [← h4]
  obtain ⟨t, rfl⟩ := hy
  by_cases h5 : e ≤ y.length
  · rw [List.drop_append_of_le_length h5]
    refine List.IsPrefix.isInfix ?_
    rw [List.take_append]
    exact ⟨_, by rw [List.take_of_length_le (by simp; omega)]⟩
  · rw [List.drop_eq_nil_of_le (by omega)]; exact List.nil_infix

/-! ## Counting the marks -/

theorem phase {s a e : ℕ} (hs : 0 < s) :
    ((range s).filter fun c => (a + c) / s < (a + e + c) / s).card ≤ min e s := by
  refine le_min ?_ ((card_filter_le _ _).trans (by simp))
  have key : ∀ c, (a + c) / s < (a + e + c) / s → ∃ i, i < e ∧ (a + c + 1 + i) % s = 0 := by
    intro c hc
    set z := (a + c) / s + 1 with hz
    have h3 : z * s ≤ a + e + c := (Nat.le_div_iff_mul_le hs).1 hc
    have h4 : a + c < z * s := by have := Nat.lt_mul_div_succ (a + c) hs; rw [mul_comm]; exact this
    exact ⟨z * s - 1 - a - c, by omega, by rw [show a + c + 1 + (z * s - 1 - a - c) = z * s by omega]; simp⟩
  choose! f hf hf' using key
  conv_rhs => rw [← card_range e]
  refine card_le_card_of_injOn f (fun c hc => mem_coe.2 (mem_range.2 (hf c (mem_filter.1 hc).2))) ?_
  intro c hc c' hc' hcc
  have h1 := hf' c (mem_filter.1 hc).2
  have h2 := hf' c' (mem_filter.1 hc').2
  have h3 := mem_range.1 (mem_filter.1 hc).1
  have h4 := mem_range.1 (mem_filter.1 hc').1
  rw [← hcc] at h2
  have h5 : (a + 1 + f c + c) ≡ (a + 1 + f c + c') [MOD s] := by
    unfold Nat.ModEq
    rw [show a + 1 + f c + c = a + c + 1 + f c by ring, show a + 1 + f c + c' = a + c' + 1 + f c by ring, h1, h2]
  have h6 := Nat.ModEq.add_left_cancel' _ h5
  unfold Nat.ModEq at h6
  rwa [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h6

/-- a good phase -/
theorem good_phase (h : Closed V sp) {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) : ∃ c,
    (mk V sp s m c).card * s ≤ ∑ w ∈ V.filter (fun w => (sp w).1.length ≤ m), min (sp w).1.length s := by
  have h1 : ∑ c ∈ range s, (mk V sp s m c).card ≤
      ∑ w ∈ V.filter (fun w => (sp w).1.length ≤ m), min (sp w).1.length s := by
    have e : ∀ c, mk V sp s m c ⊆ (V.filter fun w => (sp w).1.length ≤ m).filter fun w => m < w.length ∧
        ∃ v e, nx sp m w = some (v, e) ∧
          (dst sp m v.length v + c) / s < (dst sp m v.length v + e + c) / s := by
      intro c w hw
      obtain ⟨a1, a2, v, e, a3, a4⟩ := mem_filter.1 hw
      refine mem_filter.2 ⟨mem_filter.2 ⟨a1, ?_⟩, a2, v, e, a3, a4⟩
      unfold nx at a3
      split_ifs at a3 with b1 b2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj a3); simp at a4
      · omega
    refine (sum_le_sum fun c _ => card_le_card (e c)).trans ?_
    simp only [card_filter]
    rw [sum_comm]
    refine sum_le_sum fun w hw => ?_
    obtain ⟨b1, b2⟩ := mem_filter.1 hw
    rw [← card_filter]
    by_cases hl : m < w.length
    swap
    · rw [filter_eq_empty_iff.2 fun c _ hc => hl hc.1]; simp
    rcases hx : nx sp m w with _ | ⟨v, e⟩
    · rw [filter_eq_empty_iff.2 fun c _ hc => by obtain ⟨-, v, e, h, -⟩ := hc; simp at h]; simp
    · obtain ⟨-, -, -, -, a5, -⟩ := nx_some h hm b1 hl hx
      refine le_trans (card_le_card (t := (range s).filter fun c => (dst sp m v.length v + c) / s <
        (dst sp m v.length v + e + c) / s) fun c hc => ?_) ((phase hs).trans ?_)
      · obtain ⟨c1, -, v', e', c2, c3⟩ := mem_filter.1 hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj c2)
        exact mem_filter.2 ⟨c1, c3⟩
      · rcases a5 with rfl | rfl <;> omega
  by_contra hcon
  push Not at hcon
  have h2 : ∑ c ∈ range s, (∑ w ∈ V.filter (fun w => (sp w).1.length ≤ m), min (sp w).1.length s) <
      ∑ c ∈ range s, (mk V sp s m c).card * s :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.2 hs⟩ fun c _ => hcon c
  rw [sum_const, card_range, smul_eq_mul, ← sum_mul, mul_comm] at h2
  exact absurd (Nat.mul_le_mul_right s h1) (not_le.2 h2)

/-! ## Both sides -/

/-- the mirror image -/
noncomputable def rsp (sp : List α → List α × List α) (w : List α) : List α × List α :=
  ((sp w.reverse).2.reverse, (sp w.reverse).1.reverse)

theorem Closed.rev (h : Closed V sp) : Closed (V.image List.reverse) (rsp sp) := by
  refine ⟨fun w hw h2 => ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
  rw [List.length_reverse] at h2
  obtain ⟨h1, h3, h4, h5, h6⟩ := h.split u hu h2
  simp only [rsp, List.reverse_reverse]
  refine ⟨?_, mem_image_of_mem _ h4, mem_image_of_mem _ h3, by simpa using h6, by simpa using h5⟩
  rw [← List.reverse_append, ← h1]

theorem Pc.rev {I : Finset (List α)} {s : ℕ} {y : List α} (h : Pc I s y) :
    Pc (I.image List.reverse) s y.reverse := by
  obtain ⟨a, z, b, h1, h2, h3, h4⟩ := h
  refine ⟨b.reverse, z.reverse, a.reverse, by rw [h1]; simp, by simpa using h3, by simpa using h2, ?_⟩
  rcases h4 with rfl | ⟨x, h5, h6⟩
  · left; rfl
  · right; exact ⟨x.reverse, mem_image_of_mem _ h5, List.reverse_infix.2 h6⟩

/-- the cover of one scale -/
noncomputable def GI (V : Finset (List α)) (sp : List α → List α × List α) (s m c c' : ℕ) : Finset (List α) :=
  V.filter (fun w => s ≤ w.length ∧ w.length ≤ m) ∪
    ((mk V sp s m c ∪ sinks V sp m).image (fun x => x.take m) ∪
    ((mk (V.image List.reverse) (rsp sp) s m c' ∪ sinks (V.image List.reverse) (rsp sp) m).image
      (fun x => x.take m)).image List.reverse)

theorem gi_covers (h : Closed V sp) {T : List α} (hT : T ∈ V) (hV : ∀ w ∈ V, w <:+: T) {s m : ℕ} (hs : 0 < s)
    (hm : 1 ≤ m) (c c' : ℕ) : Covers T s m (GI V sp s m c c') := by
  constructor
  · intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨h1, -, h2⟩ := mem_filter.1 hx; exact ⟨hV x h1, by omega⟩
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨w, h1, rfl⟩ := mem_image.1 hx
      have h2 : w ∈ V := by
        rcases mem_union.1 h1 with h | h <;> exact (mem_filter.1 h).1
      exact ⟨(List.take_prefix _ _).isInfix.trans (hV w h2), by simp; omega⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
      obtain ⟨w, h1, rfl⟩ := mem_image.1 hu
      have h2 : w ∈ V.image List.reverse := by
        rcases mem_union.1 h1 with h | h <;> exact (mem_filter.1 h).1
      obtain ⟨w', h3, rfl⟩ := mem_image.1 h2
      refine ⟨?_, by simp; omega⟩
      have := List.reverse_infix.2 (List.take_prefix m w'.reverse).isInfix
      rw [List.reverse_reverse] at this
      exact this.trans (hV w' h3)
  · have small : ∀ w ∈ V, w.length ≤ m → ∀ y, y <:+: w → Pc (GI V sp s m c c') s y := by
      intro w hw h1 y hy
      by_cases h2 : w.length < s
      · exact Pc.small (hy.length_le.trans_lt h2)
      · exact Pc.in_ hs (mem_union_left _ (mem_filter.2 ⟨hw, by omega, h1⟩)) hy
    have pre : ∀ w ∈ V, ∀ y, y <+: w → y.length ≤ m → Pc (GI V sp s m c c') s y := by
      intro w hw y hy hym
      by_cases h1 : w.length ≤ m
      · exact small w hw h1 y hy.isInfix
      · exact (prefix_pc h hs hm (c := c) hw (by omega) hy hym).mono
          (subset_union_left.trans subset_union_right)
    have suf : ∀ w ∈ V, ∀ y, y <:+ w → y.length ≤ m → Pc (GI V sp s m c c') s y := by
      intro w hw y hy hym
      by_cases h1 : w.length ≤ m
      · exact small w hw h1 y hy.isInfix
      · have := (prefix_pc h.rev hs hm (c := c') (w := w.reverse) (y := y.reverse) (mem_image_of_mem _ hw)
          (by simp; omega) (List.reverse_prefix.2 hy) (by simpa using hym)).rev
        rw [List.reverse_reverse] at this
        exact this.mono (subset_union_right.trans subset_union_right)
    have all : ∀ (k : ℕ) (w : List α), w.length ≤ k → w ∈ V → ∀ y, y <:+: w → y.length ≤ m →
        ∃ y₁ y₂, y = y₁ ++ y₂ ∧ Pc (GI V sp s m c c') s y₁ ∧ Pc (GI V sp s m c c') s y₂ := by
      intro k
      induction k with
      | zero =>
        intro w h1 _ y hy _
        have := hy.length_le
        exact ⟨[], y, rfl, Pc.small (by simpa using hs), Pc.small (by omega)⟩
      | succ k ih =>
        intro w h1 hw y hy hym
        by_cases h2 : w.length ≤ m
        · exact ⟨[], y, rfl, Pc.small (by simpa using hs), small w hw h2 y hy⟩
        obtain ⟨e, hu, hv, n1, n2⟩ := h.split w hw (by omega)
        obtain ⟨l1, l2, l3⟩ := h.len hw (by omega)
        set u := (sp w).1
        set v := (sp w).2
        obtain ⟨a, b, hab⟩ := hy
        rw [e] at hab
        rcases List.append_eq_append_iff.1 (show a ++ y ++ b = u ++ v from hab) with ⟨t, t1, t2⟩ | ⟨t, t1, t2⟩
        · -- `a ++ y` is a prefix of `u`
          exact ih u (by omega) hu y ⟨a, t, t1.symm⟩ hym
        · rcases List.append_eq_append_iff.1 (show a ++ y = u ++ t from t1) with ⟨t', r1, r2⟩ | ⟨t', r1, r2⟩
          · -- `y = t' ++ t` with `u = a ++ t'`
            refine ⟨t', t, r2, suf u hu t' ⟨a, r1.symm⟩ ?_, pre v hv t ⟨b, t2.symm⟩ ?_⟩ <;>
              · rw [r2, List.length_append] at hym; omega
          · exact ih v (by omega) hv y ⟨t', b, by rw [← r2, ← t2]⟩ hym
    exact all T.length T le_rfl hT

end Grammar
