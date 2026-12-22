import Grammar.Avail

/-! # Every substring is a product of references of the grammar -/

namespace Grammar

variable {α : Type}

theorem WF.init {G : Gram α} {r : List (α ⊕ ℕ)} (h : WF (G ++ [r])) : WF G := fun i r' hi =>
  h i r' (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi)

theorem symbol_append {vals vals' : List (List α)} {e : α ⊕ ℕ}
    (h : ∀ j : ℕ, e = Sum.inr j → j < vals.length) : symbol (vals ++ vals') e = symbol vals e := by
  rcases e with a | j
  · rfl
  · simp only [symbol, List.getD_eq_getElem?_getD, List.getElem?_append_left (h j rfl)]

/-- the value of a rule is the product of its symbols -/
theorem val_eq {G : Gram α} (hG : WF G) {i : ℕ} {r : List (α ⊕ ℕ)} (h : G[i]? = some r) :
    (values G)[i]? = some (r.flatMap (symbol (values G))) := by
  induction G using List.reverseRecOn with
  | nil => simp at h
  | append_singleton G r' ih =>
    have key : ∀ r'' : List (α ⊕ ℕ), (∀ j : ℕ, Sum.inr j ∈ r'' → j < G.length) →
        r''.flatMap (symbol (values (G ++ [r']))) = r''.flatMap (symbol (values G)) := by
      intro r'' hr
      rw [values_snoc, List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.map_congr_left fun e he => symbol_append fun j hj => ?_
      subst hj
      rw [values_length]; exact hr j he
    rcases Nat.lt_trichotomy i G.length with hi | hi | hi
    · have h' : G[i]? = some r := by rwa [List.getElem?_append_left hi] at h
      rw [key r fun j hj => ((hG i r h).2 j hj).trans hi, values_snoc,
        List.getElem?_append_left (by rwa [values_length])]
      exact ih hG.init h'
    · subst hi
      have h' : r' = r := by simpa using h
      subst h'
      rw [key r' fun j hj => (hG _ r' h).2 j hj, values_snoc, ← values_length G]
      simp
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

theorem symbol_inr {G : Gram α} {j : ℕ} (hG : WF G) {r : List (α ⊕ ℕ)} (h : G[j]? = some r) :
    symbol (values G) (.inr j) = r.flatMap (symbol (values G)) := by
  simp [symbol, List.getD_eq_getElem?_getD, val_eq hG h]

/-! ## Splitting -/

section split
variable {β : Type} (g : β → List α)

theorem prefix_split : ∀ (r : List β) (u y : List α), u ++ y = r.flatMap g → u ≠ [] →
    ∃ m e r₂ p, r = m ++ e :: r₂ ∧ u = m.flatMap g ++ p ∧ p ≠ [] ∧ p <+: g e := by
  intro r
  induction r with
  | nil => intro u y h hu; simp at h; exact absurd h.1 hu
  | cons e r ih =>
    intro u y h hu
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
    · exact ⟨[], e, r, u, by simp, by simp, hu, ⟨a, h1.symm⟩⟩
    · by_cases ha : a = []
      · subst ha
        exact ⟨[], e, r, u, by simp, by simp, hu, by rw [h1]; simp⟩
      · obtain ⟨m, e', r₂, p, k1, k2, k3, k4⟩ := ih a y h2.symm ha
        exact ⟨e :: m, e', r₂, p, by simp [k1], by simp [h1, k2], k3, k4⟩

theorem suffix_split : ∀ (r : List β) (x u : List α), x ++ u = r.flatMap g → u ≠ [] →
    ∃ r₁ e m s, r = r₁ ++ e :: m ∧ u = s ++ m.flatMap g ∧ s ≠ [] ∧ s <:+ g e := by
  intro r
  induction r with
  | nil => intro x u h hu; simp at h; exact absurd h.2 hu
  | cons e r ih =>
    intro x u h hu
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
    · by_cases ha : a = []
      · subst ha
        obtain ⟨r₁, e', m, s, k1, k2⟩ := ih [] u (by simpa using h2) hu
        exact ⟨e :: r₁, e', m, s, by simp [k1], k2⟩
      · exact ⟨[], e, r, a, by simp, h2, ha, ⟨x, h1.symm⟩⟩
    · obtain ⟨r₁, e', m, s, k1, k2⟩ := ih a u h2.symm hu
      exact ⟨e :: r₁, e', m, s, by simp [k1], k2⟩

theorem infix_split : ∀ (r : List β) (x u y : List α), x ++ u ++ y = r.flatMap g → u ≠ [] →
    (∃ r₁ e r₂, r = r₁ ++ e :: r₂ ∧ u <:+: g e) ∨
    ∃ r₁ e m e' r₂ s p, r = r₁ ++ e :: (m ++ e' :: r₂) ∧ u = s ++ m.flatMap g ++ p ∧ s ≠ [] ∧
      s <:+ g e ∧ p ≠ [] ∧ p <+: g e' := by
  intro r
  induction r with
  | nil => intro x u y h hu; simp at h; exact absurd h.2.1 hu
  | cons e r ih =>
    intro x u y h hu
    rw [List.flatMap_cons, List.append_assoc] at h
    have again : ∀ x', x' ++ u ++ y = r.flatMap g → _ := fun x' h' => ih x' u y h' hu
    have lift : ((∃ r₁ e r₂, r = r₁ ++ e :: r₂ ∧ u <:+: g e) ∨
        ∃ r₁ e m e' r₂ s p, r = r₁ ++ e :: (m ++ e' :: r₂) ∧ u = s ++ m.flatMap g ++ p ∧ s ≠ [] ∧
          s <:+ g e ∧ p ≠ [] ∧ p <+: g e') → ((∃ r₁ e' r₂, e :: r = r₁ ++ e' :: r₂ ∧ u <:+: g e') ∨
        ∃ r₁ e₁ m e' r₂ s p, e :: r = r₁ ++ e₁ :: (m ++ e' :: r₂) ∧ u = s ++ m.flatMap g ++ p ∧
          s ≠ [] ∧ s <:+ g e₁ ∧ p ≠ [] ∧ p <+: g e') := by
      rintro (⟨r₁, e', r₂, k1, k2⟩ | ⟨r₁, e₁, m, e', r₂, s, p, k1, k2⟩)
      · exact Or.inl ⟨e :: r₁, e', r₂, by simp [k1], k2⟩
      · exact Or.inr ⟨e :: r₁, e₁, m, e', r₂, s, p, by simp [k1], k2⟩
    rcases List.append_eq_append_iff.1 h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
    · by_cases ha : a = []
      · subst ha
        exact lift (again [] (by simpa using h2))
      · rcases List.append_eq_append_iff.1 h2 with ⟨c, h3, h4⟩ | ⟨c, h3, h4⟩
        · exact Or.inl ⟨[], e, r, by simp, ⟨x, c, by rw [h1, h3]; simp⟩⟩
        · by_cases hc : c = []
          · subst hc
            exact Or.inl ⟨[], e, r, by simp, ⟨x, [], by rw [h1, h3]; simp⟩⟩
          · obtain ⟨m, e', r₂, p, k1, k2, k3, k4⟩ := prefix_split g r c y h4.symm hc
            exact Or.inr ⟨[], e, m, e', r₂, a, p, by simp [k1], by rw [h3, k2]; simp, ha,
              ⟨x, h1.symm⟩, k3, k4⟩
    · exact lift (again a (by rw [List.append_assoc]; exact h2.symm))

end split

/-! ## Pieces -/

variable (G : Gram α) (P : List α → Prop) (f : List α → ℝ)

open Classical in
/-- the cost of a reference -/
noncomputable def phi (e : α ⊕ ℕ) : ℝ :=
  if P (symbol (values G) e) then f (symbol (values G) e) else 0

/-- the cost of a list of rules -/
noncomputable def rcost (L : Gram α) : ℝ := (L.map fun r => (r.map (phi G P f)).sum).sum

/-- a value of the grammar -/
def IsVal (q : List α) : Prop := ∃ e : α ⊕ ℕ, q = symbol (values G) e

variable {G P f}

theorem phi_nonneg (hf : ∀ q, 0 ≤ f q) (e : α ⊕ ℕ) : 0 ≤ phi G P f e := by
  unfold phi; split_ifs; exacts [hf _, le_rfl]

theorem sum_phi_nonneg (hf : ∀ q, 0 ≤ f q) (r : List (α ⊕ ℕ)) : 0 ≤ (r.map (phi G P f)).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx; exact phi_nonneg hf e

theorem rcost_nonneg (hf : ∀ q, 0 ≤ f q) (L : Gram α) : 0 ≤ rcost G P f L :=
  List.sum_nonneg fun x hx => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx; exact sum_phi_nonneg hf r

theorem rcost_succ {i : ℕ} {r : List (α ⊕ ℕ)} (h : G[i]? = some r) :
    rcost G P f (G.take (i + 1)) = rcost G P f (G.take i) + (r.map (phi G P f)).sum := by
  rw [List.take_add_one, h]; simp [rcost]

theorem rcost_mono (hf : ∀ q, 0 ≤ f q) {i j : ℕ} (h : i ≤ j) :
    rcost G P f (G.take i) ≤ rcost G P f (G.take j) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rcases e : G[j]? with _ | r
    · rw [List.take_add_one, e]; simpa using ih
    · rw [rcost_succ e]; linarith [sum_phi_nonneg (G := G) (P := P) hf r]

/-- `u` is a product of values with total cost at most `c` -/
def Pcs (G : Gram α) (f : List α → ℝ) (u : List α) (c : ℝ) : Prop :=
  ∃ ps : List (List α), ps.flatten = u ∧ (∀ q ∈ ps, IsVal G q) ∧ (ps.map f).sum ≤ c

theorem Pcs.append {u u' : List α} {c c' : ℝ} (h : Pcs G f u c) (h' : Pcs G f u' c') :
    Pcs G f (u ++ u') (c + c') := by
  obtain ⟨p, h1, h2, h3⟩ := h
  obtain ⟨p', h1', h2', h3'⟩ := h'
  refine ⟨p ++ p', by simp [h1, h1'], fun q hq => ?_, by simp; linarith⟩
  rcases List.mem_append.1 hq with hq | hq
  exacts [h2 q hq, h2' q hq]

theorem Pcs.mono {u : List α} {c c' : ℝ} (h : Pcs G f u c) (hc : c ≤ c') : Pcs G f u c' := by
  obtain ⟨p, h1, h2, h3⟩ := h; exact ⟨p, h1, h2, h3.trans hc⟩

/-- a row of complete symbols -/
theorem Pcs.row (m : List (α ⊕ ℕ)) (hP : ∀ e ∈ m, P (symbol (values G) e)) :
    Pcs G f (m.flatMap (symbol (values G))) (m.map (phi G P f)).sum := by
  refine ⟨m.map (symbol (values G)), by rw [List.flatMap_def], ?_, le_of_eq ?_⟩
  · intro q hq; obtain ⟨e, -, rfl⟩ := List.mem_map.1 hq; exact ⟨e, rfl⟩
  · rw [List.map_map]
    congr 1
    exact List.map_congr_left fun e he => by simp [phi, hP e he]

theorem mem_infix {β : Type} {g : β → List α} {m : List β} {e : β} (h : e ∈ m) :
    g e <:+: m.flatMap g := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h
  exact ⟨a.flatMap g, b.flatMap g, by simp⟩

variable (hG : WF G) (hP : ∀ u v, P v → u <:+: v → P u) (hf : ∀ q, 0 ≤ f q)
include hG hP hf

/-- parts of one symbol -/
theorem symbol_part {i : ℕ} (Q : List α → List α → Prop) (k : ℝ) (hk : 1 ≤ k)
    (hQ : ∀ u v, Q u v → u <:+: v)
    (ih : ∀ j, j < i → ∀ r, G[j]? = some r → ∀ u, u ≠ [] → P u →
      Q u (r.flatMap (symbol (values G))) → Pcs G f u (k * rcost G P f (G.take (j + 1))))
    {r : List (α ⊕ ℕ)} (hr : G[i]? = some r) {e : α ⊕ ℕ} (he : e ∈ r) {u : List α} (hu : u ≠ [])
    (hPu : P u) (h : Q u (symbol (values G) e)) :
    Pcs G f u (k * rcost G P f (G.take i) + phi G P f e) := by
  rcases e with a | j
  · have h1 : u = [a] := by
      have h2 : u.Sublist [a] := (hQ _ _ h).sublist
      rcases List.sublist_singleton.1 h2 with h3 | h3
      · exact absurd h3 hu
      · exact h3
    subst h1
    have h2 := Pcs.row (G := G) (P := P) (f := f) [Sum.inl a] (by simpa [symbol] using hPu)
    refine (by simpa [symbol] using h2 : Pcs G f [a] _).mono ?_
    have := rcost_nonneg (G := G) (P := P) hf (G.take i)
    simp only [phi]
    nlinarith
  · have hj := (hG i r hr).2 j he
    have hi : i < G.length := (List.getElem?_eq_some_iff.1 hr).1
    have hrj : G[j]? = some G[j] := List.getElem?_eq_getElem (hj.trans hi)
    rw [symbol_inr hG hrj] at h
    refine (ih j hj _ hrj u hu hPu h).mono ?_
    have h1 := rcost_mono (G := G) (P := P) hf (show j + 1 ≤ i from hj)
    have h2 := phi_nonneg (G := G) (P := P) hf (Sum.inr j)
    nlinarith

theorem prefix_pcs (i : ℕ) : ∀ r, G[i]? = some r → ∀ u, u ≠ [] → P u →
    u <+: r.flatMap (symbol (values G)) → Pcs G f u (1 * rcost G P f (G.take (i + 1))) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rintro r hr u hu hPu ⟨y, hy⟩
    obtain ⟨m, e, r₂, p, k1, k2, k3, k4⟩ := prefix_split _ r u y hy hu
    have h1 := symbol_part hG hP hf (fun u v => u <+: v) 1 le_rfl (fun _ _ h => h.isInfix) ih hr
      (e := e) (by rw [k1]; simp) k3 (hP _ _ hPu (by rw [k2]; exact (List.suffix_append _ _).isInfix)) k4
    have h2 := Pcs.row (G := G) (P := P) (f := f) m fun e' he' =>
      hP _ _ hPu (by rw [k2]; exact (mem_infix he').trans (List.prefix_append _ _).isInfix)
    rw [k2]
    refine (h2.append h1).mono ?_
    rw [rcost_succ hr, k1]
    have := sum_phi_nonneg (G := G) (P := P) hf r₂
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    linarith

theorem suffix_pcs (i : ℕ) : ∀ r, G[i]? = some r → ∀ u, u ≠ [] → P u →
    u <:+ r.flatMap (symbol (values G)) → Pcs G f u (1 * rcost G P f (G.take (i + 1))) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rintro r hr u hu hPu ⟨x, hx⟩
    obtain ⟨r₁, e, m, s, k1, k2, k3, k4⟩ := suffix_split _ r x u hx hu
    have h1 := symbol_part hG hP hf (fun u v => u <:+ v) 1 le_rfl (fun _ _ h => h.isInfix) ih hr
      (e := e) (by rw [k1]; simp) k3 (hP _ _ hPu (by rw [k2]; exact (List.prefix_append _ _).isInfix)) k4
    have h2 := Pcs.row (G := G) (P := P) (f := f) m fun e' he' =>
      hP _ _ hPu (by rw [k2]; exact (mem_infix he').trans (List.suffix_append _ _).isInfix)
    rw [k2]
    refine (h1.append h2).mono ?_
    rw [rcost_succ hr, k1]
    have := sum_phi_nonneg (G := G) (P := P) hf r₁
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    linarith

/-- every substring of a value is a product of references with at most twice their total cost -/
theorem infix_pcs (i : ℕ) : ∀ r, G[i]? = some r → ∀ u, u ≠ [] → P u →
    u <:+: r.flatMap (symbol (values G)) → Pcs G f u (2 * rcost G P f (G.take (i + 1))) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rintro r hr u hu hPu ⟨x, y, hx⟩
    rcases infix_split _ r x u y hx hu with ⟨r₁, e, r₂, k1, k2⟩ | ⟨r₁, e, m, e', r₂, s, p, k1, k2, k3, k4, k5, k6⟩
    · refine (symbol_part hG hP hf (fun u v => u <:+: v) 2 (by norm_num) (fun _ _ h => h) ih hr
        (e := e) (by rw [k1]; simp) hu hPu k2).mono ?_
      rw [rcost_succ hr, k1]
      have a1 := sum_phi_nonneg (G := G) (P := P) hf r₁
      have a2 := sum_phi_nonneg (G := G) (P := P) hf r₂
      have a3 := phi_nonneg (G := G) (P := P) hf e
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      linarith
    · have h1 := symbol_part hG hP hf (fun u v => u <:+ v) 1 le_rfl (fun _ _ h => h.isInfix)
        (fun j _ => suffix_pcs hG hP hf j) hr (e := e) (by rw [k1]; simp) k3
        (hP _ _ hPu ⟨[], m.flatMap (symbol (values G)) ++ p, by rw [k2]; simp⟩) k4
      have h2 := Pcs.row (G := G) (P := P) (f := f) m fun e₁ he₁ =>
        hP _ _ hPu ((mem_infix he₁).trans ⟨s, p, by rw [k2]⟩)
      have h3 := symbol_part hG hP hf (fun u v => u <+: v) 1 le_rfl (fun _ _ h => h.isInfix)
        (fun j _ => prefix_pcs hG hP hf j) hr (e := e') (by rw [k1]; simp) k5
        (hP _ _ hPu ⟨s ++ m.flatMap (symbol (values G)), [], by rw [k2]; simp⟩) k6
      rw [k2]
      refine ((h1.append h2).append h3).mono ?_
      rw [rcost_succ hr, k1]
      have a1 := sum_phi_nonneg (G := G) (P := P) hf r₁
      have a2 := sum_phi_nonneg (G := G) (P := P) hf r₂
      have a3 := sum_phi_nonneg (G := G) (P := P) hf m
      have a4 := phi_nonneg (G := G) (P := P) hf e
      have a5 := phi_nonneg (G := G) (P := P) hf e'
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      linarith

end Grammar
