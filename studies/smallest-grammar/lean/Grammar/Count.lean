import Grammar.Subst
import Grammar.Sanity

/-! # Counting: one of the shapes has no small grammar -/

open Classical Finset

namespace Grammar.Low

/-- a grammar as one string with separators -/
def code (G : Gram Bool) : List (Option (Bool ⊕ ℕ)) := G.flatMap fun r => none :: r.map some

theorem code_split : ∀ (r r' : List (Bool ⊕ ℕ)) (G G' : Gram Bool),
    r.map some ++ code G = r'.map some ++ code G' → r = r' ∧ code G = code G' := by
  intro r
  induction r with
  | nil =>
    intro r' G G' h
    rcases r' with _ | ⟨a, r'⟩
    · exact ⟨rfl, by simpa using h⟩
    · rcases G with _ | ⟨g, G⟩ <;> simp [code] at h
  | cons a r ih =>
    intro r' G G' h
    rcases r' with _ | ⟨a', r'⟩
    · rcases G' with _ | ⟨g, G'⟩ <;> simp [code] at h
    · simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := ih r' G G' h.2
      exact ⟨by rw [h.1, h1], h2⟩

theorem code_inj : ∀ G G' : Gram Bool, code G = code G' → G = G' := by
  intro G
  induction G with
  | nil => intro G' h; rcases G' with _ | ⟨g, G'⟩ <;> simp [code] at h ⊢
  | cons r G ih =>
    intro G' h
    rcases G' with _ | ⟨r', G'⟩
    · simp [code] at h
    · have h' : r.map some ++ code G = r'.map some ++ code G' := by simpa [code] using h
      obtain ⟨h1, h2⟩ := code_split r r' G G' h'
      rw [h1, ih G' h2]

theorem size_cons {α : Type} (r : List (α ⊕ ℕ)) (G : Gram α) : size (r :: G) = r.length + size G := by
  simp [size]

theorem code_length (G : Gram Bool) : (code G).length = size G + G.length := by
  induction G with
  | nil => rfl
  | cons r G ih =>
    have : code (r :: G) = none :: (r.map some ++ code G) := by simp [code]
    rw [this, size_cons]; simp [ih]; omega

theorem length_le_size {α : Type} (G : Gram α) (h : ∀ r ∈ G, r ≠ []) : G.length ≤ size G := by
  induction G with
  | nil => simp
  | cons r G ih =>
    have h1 := ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    have h2 := List.length_pos_iff.2 (h r List.mem_cons_self)
    rw [size_cons]; simp; omega

/-- at most `(s+4)^(2s)` strings have a grammar of size at most `s` -/
theorem count (F : Finset (List Bool)) (s : ℕ) (hF : ∀ T ∈ F, T ≠ [] ∧ smallest T ≤ s) :
    F.card ≤ (s + 4) ^ (2 * s) := by
  let A : Finset (Option (Option (Bool ⊕ ℕ))) :=
    insert none (insert (some none) ((univ.image fun b : Bool => some (some (Sum.inl b))) ∪
      (range s).image fun j => some (some (Sum.inr j))))
  have hA : A.card ≤ s + 4 := by
    have h1 : ((univ.image fun b : Bool => some (some (Sum.inl b : Bool ⊕ ℕ))) ∪
      (range s).image fun j => some (some (Sum.inr j : Bool ⊕ ℕ))).card ≤ 2 + s :=
      (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp))
        (card_image_le.trans (by simp)))
    have h2 := (card_insert_le (none : Option (Option (Bool ⊕ ℕ))) _).trans
      (Nat.succ_le_succ ((card_insert_le (some none) _).trans (Nat.succ_le_succ h1)))
    exact h2.trans (by omega)
  have key : ∀ T : List Bool, ∃ G : Gram Bool, T ∈ F → Generates G T ∧ size G ≤ s := by
    intro T
    by_cases h : T ∈ F
    · obtain ⟨G, h1, h2⟩ := smallest_spec T (hF T h).1
      exact ⟨G, fun _ => ⟨h1, h2.trans_le (hF T h).2⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose g hg using key
  have hlen : ∀ T ∈ F, (g T).length ≤ s := fun T hT =>
    (length_le_size _ fun r hr => by
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
      exact ((hg T hT).1.1 i r (by rw [List.getElem?_eq_getElem hi, e])).1).trans (hg T hT).2
  calc F.card ≤ (Fintype.piFinset fun _ : Fin (2 * s) => A).card := by
        refine card_le_card_of_injOn (fun T i => (code (g T))[i.val]?) (fun T hT => ?_) ?_
        · refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
          show (code (g T))[i.val]? ∈ A
          rcases e : (code (g T))[i.val]? with _ | a
          · exact mem_insert_self _ _
          have ha := List.mem_of_getElem? e
          obtain ⟨r, hr, ha⟩ := List.mem_flatMap.1 ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact mem_insert_of_mem (mem_insert_self _ _)
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
          refine mem_insert_of_mem (mem_insert_of_mem ?_)
          rcases y with b | j
          · exact mem_union_left _ (mem_image.2 ⟨b, mem_univ _, rfl⟩)
          · obtain ⟨i', hi', e'⟩ := List.getElem_of_mem hr
            have := ((hg T hT).1.1 i' r (by rw [List.getElem?_eq_getElem hi', e'])).2 j hy
            have := hlen T hT
            exact mem_union_right _ (mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩)
        · intro T hT T' hT' e
          have hc : code (g T) = code (g T') := by
            apply List.ext_getElem?
            intro i
            by_cases hi : i < 2 * s
            · exact congrFun e ⟨i, hi⟩
            · have h1 := code_length (g T)
              have h2 := code_length (g T')
              have := (hg T hT).2; have := (hg T' hT').2
              have := hlen T hT; have := hlen T' hT'
              rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
          have hG := code_inj _ _ hc
          have h1 := (hg T hT).1.2
          have h2 := (hg T' hT').1.2
          rw [hG, h2] at h1
          exact (Option.some.inj h1).symm
    _ = A.card ^ (2 * s) := by simp [Fintype.card_piFinset]
    _ ≤ _ := Nat.pow_le_pow_left hA _

/-- the string with shape `x` -/
noncomputable def str (r : ℕ) (x : ℕ → ℕ) : List Bool := (List.range (Mm r)).map (sh r x)

def ext (r : ℕ) (f : Fin r → ℕ) (i : ℕ) : ℕ :=
  if i = 1 then 1 else if h : 2 ≤ i ∧ i < r + 2 then f ⟨i - 2, by omega⟩ else 0

theorem ext_lt {r : ℕ} {f : Fin r → ℕ} (hf : ∀ i : Fin r, f i < 4 ^ (i.val + 2)) (i : ℕ) :
    ext r f i < 4 ^ i := by
  unfold ext
  split_ifs with h1 h2
  · subst h1; norm_num
  · have := hf ⟨i - 2, by omega⟩
    simpa [Nat.sub_add_cancel h2.1] using this
  · positivity

theorem str_inj {r : ℕ} {f f' : Fin r → ℕ} (hf : ∀ i : Fin r, f i < 4 ^ (i.val + 2))
    (hf' : ∀ i : Fin r, f' i < 4 ^ (i.val + 2)) (h : str r (ext r f) = str r (ext r f')) : f = f' := by
  funext i
  have hx := ext_lt hf
  have hx' := ext_lt hf'
  have ei : ∀ g : Fin r → ℕ, ext r g (i.val + 2) = g i := fun g => by
    unfold ext; rw [if_neg (by omega), dif_pos ⟨by omega, by omega⟩]; rfl
  have hB : IsB r (ext r f) (4 ^ (i.val + 2) + ext r f (i.val + 2)) :=
    Or.inr ⟨_, by omega, by omega, rfl⟩
  have hl := isB_high hx hB
  have hz : 4 ^ (i.val + 2) + ext r f (i.val + 2) < Mm r := by omega
  have h1 : IsB r (ext r f) (4 ^ (i.val + 2) + ext r f (i.val + 2)) ↔
      IsB r (ext r f') (4 ^ (i.val + 2) + ext r f (i.val + 2)) := by
    have h1 := List.map_inj_left.1 h _ (List.mem_range.2 hz)
    simpa only [sh, decide_eq_decide] using h1
  have h2 := h1.1 hB
  have p1 := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show 2 ≤ i.val + 2 by omega)
  rcases h2 with h2 | ⟨k, k1, k2, h2⟩
  · omega
  · have a1 := hx (i.val + 2)
    have a2 := hx' k
    have : k = i.val + 2 := by
      rcases lt_trichotomy k (i.val + 2) with h3 | h3 | h3
      · have h9 := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show k + 1 ≤ i.val + 2 from h3)
        rw [pow_succ] at h9; omega
      · exact h3
      · have h9 := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (show i.val + 2 + 1 ≤ k from h3)
        rw [pow_succ 4 (i.val + 2)] at h9; omega
    subst this
    rw [ei, ei] at h2; omega

theorem fam_card (r : ℕ) : 2 ^ (r ^ 2) ≤ ∏ i : Fin r, 4 ^ (i.val + 2) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => 4 ^ (i + 2)) r]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add]
    refine Nat.mul_le_mul ih ?_
    rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- one of the shapes is hard -/
theorem hard {r : ℕ} (hr : 1 ≤ r) : ∃ D : Two r,
    (r:ℝ) ^ 2 / (8 * Real.log (2 + r)) ≤ smallest (str r (D.X false)) := by
  let fam : Finset (Fin r → ℕ) := Fintype.piFinset fun i => range (4 ^ (i.val + 2))
  have hfam : ∀ f ∈ fam, ∀ i : Fin r, f i < 4 ^ (i.val + 2) := fun f hf i =>
    mem_range.1 (Fintype.mem_piFinset.1 hf i)
  have hne : fam.Nonempty := ⟨fun _ => 0, Fintype.mem_piFinset.2 fun i => mem_range.2 (by positivity)⟩
  obtain ⟨f, hf, hmax⟩ := exists_max_image fam (fun f => smallest (str r (ext r f))) hne
  set s := smallest (str r (ext r f)) with hs
  have hc := count (fam.image fun f => str r (ext r f)) s (by
    intro T hT
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hT
    refine ⟨?_, hmax g hg⟩
    apply List.ne_nil_of_length_pos
    simp [str, Mm_pos])
  rw [card_image_of_injOn fun f hf g hg h => str_inj (hfam f hf) (hfam g hg) h] at hc
  have hcard : 2 ^ (r ^ 2) ≤ (s + 4) ^ (2 * s) := by
    refine le_trans ?_ hc
    rw [Fintype.card_piFinset]; simpa using fam_card r
  have hlt := ext_lt (hfam f hf)
  refine ⟨⟨fun c => if c then Function.update (ext r f) 2 (if ext r f 2 = 0 then 1 else 0) else ext r f,
    ?_, ?_, ?_, hr⟩, ?_⟩
  · intro c i
    cases c
    · simpa using hlt i
    · simp only [if_true]
      by_cases hi : i = 2
      · subst hi; rw [Function.update_self]; split_ifs <;> norm_num
      · rw [Function.update_of_ne hi]; exact hlt i
  · intro c
    cases c
    · simp [ext]
    · simp [ext, Function.update_of_ne]
  · simp only [if_true, Function.update_self, Bool.false_eq_true, if_false]
    split_ifs with h <;> omega
  · simp only [Bool.false_eq_true, if_false]
    rw [← hs]
    have h1 : (r:ℝ) ^ 2 * Real.log 2 ≤ 2 * s * Real.log (s + 4) := by
      have h2 : ((2:ℝ)) ^ (r ^ 2) ≤ ((s:ℝ) + 4) ^ (2 * s) := by exact_mod_cast hcard
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_pow, Real.log_pow] at h3
      push_cast at h3; exact h3
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hL1 : 1 ≤ Real.log (2 + r) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have hl2 : 1 / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    rw [div_le_iff₀ (by linarith)]
    rcases le_total ((r:ℝ) ^ 2) s with h4 | h4
    · nlinarith [sq_nonneg (r:ℝ), (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
    · have h5 : Real.log (s + 4) ≤ 2 * Real.log (2 + r) := by
        rw [show 2 * Real.log (2 + (r:ℝ)) = Real.log ((2 + r) ^ 2) by rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (by positivity) (by nlinarith)
      have h6 : 2 * (s:ℝ) * Real.log (s + 4) ≤ 2 * s * (2 * Real.log (2 + r)) := by gcongr
      nlinarith [sq_nonneg (r:ℝ)]

end Grammar.Low
