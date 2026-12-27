import RePairBound.Bounds

/-! The scan from the left on a list of symbols, and the same scan on cuts. -/

open Finset
set_option linter.all false
namespace RP
variable {σ : Type*}
/-- replace the pair `x y` by `z`, disjoint matches from the left -/
def rep [DecidableEq σ] (x y z : σ) : List σ → List σ
  | [] => []
  | [a] => [a]
  | a :: b :: t => if a = x ∧ b = y then z :: rep x y z t else a :: rep x y z (b :: t)
/-- the number of disjoint matches found by that scan -/
def cnt [DecidableEq σ] (x y : σ) : List σ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => if a = x ∧ b = y then cnt x y t + 1 else cnt x y (b :: t)
/-- the cuts of a row of tokens of lengths `ℓ`, from position `a` -/
def cu (ℓ : σ → ℤ) : ℤ → List σ → Finset ℤ
  | a, [] => {a}
  | a, z :: T => insert a (cu ℓ (a + ℓ z) T)
/-- the token `z` occupies the positions `p, ..., q-1` -/
def Tok (ℓ : σ → ℤ) : ℤ → List σ → ℤ → ℤ → σ → Prop
  | _, [], _, _, _ => False
  | a, z :: T, p, q, z' => (p = a ∧ q = a + ℓ z ∧ z' = z) ∨ Tok ℓ (a + ℓ z) T p q z'
variable {ℓ : σ → ℤ}
lemma cu_self (a : ℤ) (T : List σ) : a ∈ cu ℓ a T := by cases T <;> simp [cu]
lemma cu_ge {T : List σ} (h : ∀ z ∈ T, 0 < ℓ z) : ∀ {a b : ℤ}, b ∈ cu ℓ a T → a ≤ b := by
  induction T with
  | nil => intro a b hb; simp [cu] at hb; omega
  | cons z T ih =>
    intro a b hb
    rw [cu, mem_insert] at hb
    have := h z (by simp)
    rcases hb with rfl | hb
    · exact le_rfl
    · have := ih (fun z hz => h z (by simp [hz])) hb; omega
lemma cu_card {T : List σ} (h : ∀ z ∈ T, 0 < ℓ z) : ∀ a, (cu ℓ a T).card = T.length + 1 := by
  induction T with
  | nil => intro a; simp [cu]
  | cons z T ih =>
    intro a
    have h' : ∀ z ∈ T, 0 < ℓ z := fun z hz => h z (by simp [hz])
    rw [cu, card_insert_of_notMem, ih h', List.length_cons]
    intro hh; have := cu_ge h' hh; have := h z (by simp); omega
lemma cu_end {T : List σ} : ∀ a, a + (T.map ℓ).sum ∈ cu ℓ a T := by
  induction T with
  | nil => intro a; simp [cu]
  | cons z T ih => intro a; rw [cu, mem_insert, List.map_cons, List.sum_cons, ← add_assoc]; exact Or.inr (ih _)
lemma tok_ge {T : List σ} (h : ∀ z ∈ T, 0 < ℓ z) : ∀ {a p q : ℤ} {z : σ}, Tok ℓ a T p q z → a ≤ p ∧ p < q ∧ q = p + ℓ z ∧ z ∈ T := by
  induction T with
  | nil => intro a p q z h; exact h.elim
  | cons z T ih =>
    intro a p q z' ht
    have h0 := h z (by simp)
    rcases ht with ⟨rfl, rfl, rfl⟩ | ht
    · exact ⟨le_rfl, by omega, rfl, by simp⟩
    · have := ih (fun z hz => h z (by simp [hz])) ht; exact ⟨by omega, this.2.1, this.2.2.1, by simp [this.2.2.2]⟩
lemma tok_adj {T : List σ} (h : ∀ z ∈ T, 0 < ℓ z) : ∀ {a p q : ℤ} {z : σ}, Tok ℓ a T p q z → Adj (cu ℓ a T : Set ℤ) p q := by
  induction T with
  | nil => intro a p q z h; exact h.elim
  | cons z T ih =>
    intro a p q z' ht
    have h0 := h z (by simp)
    have h' : ∀ z ∈ T, 0 < ℓ z := fun z hz => h z (by simp [hz])
    rw [cu]
    rcases ht with ⟨rfl, rfl, rfl⟩ | ht
    · refine ⟨by simp, by simp [cu_self], by omega, fun c hc => ?_⟩
      rw [mem_coe, mem_insert] at hc
      rcases hc with rfl | hc
      · exact Or.inl le_rfl
      · exact Or.inr (cu_ge h' hc)
    · have g := ih h' ht
      have := tok_ge h' ht
      refine ⟨by rw [mem_coe, mem_insert]; exact Or.inr g.1, by rw [mem_coe, mem_insert]; exact Or.inr g.2.1, g.2.2.1, fun c hc => ?_⟩
      rw [mem_coe, mem_insert] at hc
      rcases hc with rfl | hc
      · left; omega
      · exact g.2.2.2 c hc
lemma adj_tok {T : List σ} (h : ∀ z ∈ T, 0 < ℓ z) : ∀ {a p q : ℤ}, Adj (cu ℓ a T : Set ℤ) p q → ∃ z, Tok ℓ a T p q z := by
  induction T with
  | nil => intro a p q ⟨h1, h2, h3, _⟩; simp [cu] at h1 h2; omega
  | cons z T ih =>
    intro a p q hA
    have h0 := h z (by simp)
    have h' : ∀ z ∈ T, 0 < ℓ z := fun z hz => h z (by simp [hz])
    obtain ⟨h1, h2, h3, h4⟩ := hA
    rw [cu, mem_coe, mem_insert] at h1 h2
    have h5 := h4 (a+ℓ z) (by rw [cu, mem_coe, mem_insert]; exact Or.inr (cu_self _ _))
    rcases h1 with rfl | h1
    · have : q ∈ cu ℓ (p+ℓ z) T := by rcases h2 with rfl | h2; exacts [absurd h3 (lt_irrefl _), h2]
      have := cu_ge h' this
      exact ⟨z, Or.inl ⟨rfl, by omega, rfl⟩⟩
    · have g1 := cu_ge h' h1
      have : q ∈ cu ℓ (a+ℓ z) T := by rcases h2 with rfl | h2; exacts [by omega, h2]
      obtain ⟨z', hz⟩ := ih h' ⟨mem_coe.2 h1, mem_coe.2 this, h3, fun c hc => h4 c (by rw [cu, mem_coe, mem_insert]; exact Or.inr hc)⟩
      exact ⟨z', Or.inr hz⟩
lemma tok_uniq {T : List σ} (h : ∀ z ∈ T, 0 < ℓ z) : ∀ {a p q q' : ℤ} {z z' : σ}, Tok ℓ a T p q z → Tok ℓ a T p q' z' → z = z' := by
  induction T with
  | nil => intro a p q q' z z' h; exact h.elim
  | cons z0 T ih =>
    intro a p q q' z z' h1 h2
    have h0 := h z0 (by simp)
    have h' : ∀ z ∈ T, 0 < ℓ z := fun z hz => h z (by simp [hz])
    rcases h1 with ⟨rfl, rfl, rfl⟩ | h1 <;> rcases h2 with ⟨e, _, rfl⟩ | h2
    · rfl
    · have := tok_ge h' h2; omega
    · have := tok_ge h' h1; omega
    · exact ih h' h1 h2
variable [DecidableEq σ]
lemma rep_mem {x y z : σ} (T : List σ) : ∀ c ∈ rep x y z T, c = z ∨ c ∈ T := by
  fun_induction rep x y z T with
  | case1 => simp
  | case2 a => simp
  | case3 a b t hh ih => intro c hc; rw [List.mem_cons] at hc; rcases hc with rfl | hc; exacts [Or.inl rfl, by rcases ih c hc with h | h <;> simp [h]]
  | case4 a b t hh ih => intro c hc; rw [List.mem_cons] at hc; rcases hc with rfl | hc; exacts [Or.inr (by simp), by rcases ih c hc with h | h; exacts [Or.inl h, Or.inr (List.mem_cons_of_mem _ h)]]
lemma rep_len {x y z : σ} (T : List σ) : (rep x y z T).length + cnt x y T = T.length := by
  fun_induction rep x y z T with
  | case1 => simp [cnt]
  | case2 a => simp [cnt]
  | case3 a b t hh ih => rw [cnt, if_pos hh]; simp only [List.length_cons]; omega
  | case4 a b t hh ih => rw [cnt, if_neg hh]; simp only [List.length_cons] at ih ⊢; omega
section
variable {x y z : σ} (hz : ℓ z = ℓ x + ℓ y)
include hz
lemma rep_cu (T : List σ) : ∀ a, cu ℓ a (rep x y z T) ⊆ cu ℓ a T := by
  fun_induction rep x y z T with
  | case1 => intro a; exact Subset.rfl
  | case2 b => intro a; exact Subset.rfl
  | case3 b c t hh ih =>
    intro a; obtain ⟨rfl, rfl⟩ := hh
    rw [cu, cu, cu, hz, ← add_assoc]
    exact insert_subset_insert _ ((ih _).trans (subset_insert _ _))
  | case4 b c t hh ih => intro a; rw [cu, cu]; exact insert_subset_insert _ (ih _)
/-- tokens after the replacement -/
lemma rep_tok (T : List σ) : ∀ {a p q : ℤ} {c : σ}, Tok ℓ a (rep x y z T) p q c → Tok ℓ a T p q c ∨ (c = z ∧ ∃ m, Tok ℓ a T p m x ∧ Tok ℓ a T m q y) := by
  fun_induction rep x y z T with
  | case1 => intro a p q c h; exact Or.inl h
  | case2 b => intro a p q c h; exact Or.inl h
  | case3 b d t hh ih =>
    intro a p q c h; obtain ⟨rfl, rfl⟩ := hh
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact Or.inr ⟨rfl, _, Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, by rw [hz]; ring, rfl⟩)⟩
    · rw [hz, ← add_assoc] at h
      rcases ih h with h | ⟨h1, m, h2, h3⟩
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr ⟨h1, m, Or.inr (Or.inr h2), Or.inr (Or.inr h3)⟩
  | case4 b d t hh ih =>
    intro a p q c h
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases ih h with h | ⟨h1, m, h2, h3⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h1, m, Or.inr h2, Or.inr h3⟩
/-- the scan in terms of cuts -/
lemma rep_step (T : List σ) (h : ∀ c ∈ T, 0 < ℓ c) : ∀ a, ∀ b ∈ cu ℓ a T, (b ∉ cu ℓ a (rep x y z T) ↔ (∃ p q, Tok ℓ a T p b x ∧ Tok ℓ a T b q y) ∧ ∀ p c, Tok ℓ a T p b c → p ∈ cu ℓ a (rep x y z T)) := by
  fun_induction rep x y z T with
  | case1 =>
    intro a b hb
    exact ⟨fun h => absurd hb h, fun h => by obtain ⟨⟨_, _, h, _⟩, _⟩ := h; exact h.elim⟩
  | case2 c =>
    intro a b hb
    refine ⟨fun h => absurd hb h, fun hh => ?_⟩
    obtain ⟨⟨p, q, h1, h2⟩, _⟩ := hh
    have := h c (by simp)
    rcases h1 with ⟨rfl, rfl, _⟩ | h1
    · rcases h2 with ⟨h2, _, _⟩ | h2
      · omega
      · exact h2.elim
    · exact h1.elim
  | case3 c d t hh ih =>
    intro a b hb; obtain ⟨rfl, rfl⟩ := hh
    have hc := h c (by simp); have hd := h d (by simp)
    have ht : ∀ c ∈ t, 0 < ℓ c := fun e he => h e (by simp [he])
    have hsub := rep_cu hz t (a+ℓ c+ℓ d)
    have eS : cu ℓ a (z :: rep c d z t) = insert a (cu ℓ (a+ℓ c+ℓ d) (rep c d z t)) := by rw [cu, hz, ← add_assoc]
    rw [eS]
    rw [cu, cu, mem_insert, mem_insert] at hb
    rcases hb with rfl | rfl | hb
    · refine ⟨fun h => absurd (mem_insert_self _ _) h, fun hh => ?_⟩
      obtain ⟨⟨p, q, h1, _⟩, _⟩ := hh; have := tok_ge h h1; omega
    · refine ⟨fun _ => ⟨⟨a, _, Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, fun p e he => ?_⟩, fun _ hh => ?_⟩
      · rcases he with ⟨rfl, _⟩ | ⟨rfl, h2, _⟩ | he
        · exact mem_insert_self _ _
        · omega
        · have := tok_ge ht he; omega
      · rw [mem_insert] at hh
        rcases hh with hh | hh
        · omega
        · have := cu_ge ht (hsub hh); omega
    · have gb := cu_ge ht hb
      have I := ih ht (a+ℓ c+ℓ d) b hb
      have nb : b ∉ insert a (cu ℓ (a+ℓ c+ℓ d) (rep c d z t)) ↔ b ∉ cu ℓ (a+ℓ c+ℓ d) (rep c d z t) := by rw [mem_insert]; constructor <;> intro hh <;> [exact fun g => hh (Or.inr g); exact fun g => by rcases g with g | g; exacts [by omega, hh g]]
      rw [nb]
      rcases gb.eq_or_lt with e | e
      · refine ⟨fun hh => absurd (e ▸ cu_self _ _) hh, fun hh => ?_⟩
        have := hh.2 (a+ℓ c) d (Or.inr (Or.inl ⟨rfl, e.symm, rfl⟩))
        rw [mem_insert] at this
        rcases this with g | g
        · omega
        · have := cu_ge ht (hsub g); omega
      · have down : ∀ p e', Tok ℓ a (c :: d :: t) p b e' ↔ Tok ℓ (a+ℓ c+ℓ d) t p b e' := by
          intro p e'
          refine ⟨fun hh => ?_, fun hh => Or.inr (Or.inr hh)⟩
          rcases hh with ⟨_, g, _⟩ | ⟨_, g, _⟩ | g
          · omega
          · omega
          · exact g
        have up : ∀ q e', Tok ℓ a (c :: d :: t) b q e' ↔ Tok ℓ (a+ℓ c+ℓ d) t b q e' := by
          intro p e'
          refine ⟨fun hh => ?_, fun hh => Or.inr (Or.inr hh)⟩
          rcases hh with ⟨g, _⟩ | ⟨g, _⟩ | g
          · omega
          · omega
          · exact g
        rw [I]; simp only [down, up]
        refine and_congr_right fun _ => ⟨fun g p e' he => mem_insert_of_mem (g p e' he), fun g p e' he => ?_⟩
        have := g p e' he; rw [mem_insert] at this
        rcases this with g' | g'
        · have := tok_ge ht he; omega
        · exact g'
  | case4 c d t hh ih =>
    intro a b hb
    have hc := h c (by simp)
    have ht : ∀ e ∈ d :: t, 0 < ℓ e := fun e he => h e (List.mem_cons_of_mem _ he)
    have hsub := rep_cu hz (d :: t) (a+ℓ c)
    rw [cu, mem_insert] at hb
    show b ∉ insert a (cu ℓ (a+ℓ c) (rep x y z (d :: t))) ↔ _ ∧ ∀ p e, _ → p ∈ insert a (cu ℓ (a+ℓ c) (rep x y z (d :: t)))
    rcases hb with rfl | hb
    · refine ⟨fun h => absurd (mem_insert_self _ _) h, fun hh => ?_⟩
      obtain ⟨⟨p, q, h1, _⟩, _⟩ := hh; have := tok_ge h h1; omega
    · have gb := cu_ge ht hb
      have I := ih ht (a+ℓ c) b hb
      have nb : b ∉ insert a (cu ℓ (a+ℓ c) (rep x y z (d :: t))) ↔ b ∉ cu ℓ (a+ℓ c) (rep x y z (d :: t)) := by rw [mem_insert]; constructor <;> intro hh <;> [exact fun g => hh (Or.inr g); exact fun g => by rcases g with g | g; exacts [by omega, hh g]]
      rw [nb]
      rcases gb.eq_or_lt with e | e
      · refine ⟨fun hh => absurd (e ▸ cu_self _ _) hh, fun hh' => ?_⟩
        obtain ⟨⟨p, q, h1, h2⟩, _⟩ := hh'
        exfalso; apply hh
        have t1 : Tok ℓ a (c :: d :: t) a b c := Or.inl ⟨rfl, e.symm, rfl⟩
        have t2 : Tok ℓ a (c :: d :: t) b (b+ℓ d) d := Or.inr (Or.inl ⟨e.symm, by rw [e], rfl⟩)
        have := (tok_adj h h1).left (tok_adj h t1); subst this
        exact ⟨tok_uniq h t1 h1, tok_uniq h t2 h2⟩
      · have down : ∀ p e', Tok ℓ a (c :: d :: t) p b e' ↔ Tok ℓ (a+ℓ c) (d :: t) p b e' := by
          intro p e'
          refine ⟨fun hh => ?_, fun hh => Or.inr hh⟩
          rcases hh with ⟨_, g, _⟩ | g
          · omega
          · exact g
        have up : ∀ q e', Tok ℓ a (c :: d :: t) b q e' ↔ Tok ℓ (a+ℓ c) (d :: t) b q e' := by
          intro p e'
          refine ⟨fun hh => ?_, fun hh => Or.inr hh⟩
          rcases hh with ⟨g, _⟩ | g
          · omega
          · exact g
        rw [I]; simp only [down, up]
        refine and_congr_right fun _ => ⟨fun g p e' he => mem_insert_of_mem (g p e' he), fun g p e' he => ?_⟩
        have := g p e' he; rw [mem_insert] at this
        rcases this with g' | g'
        · have := tok_ge ht he; omega
        · exact g'
lemma rep_pos {T : List σ} (h : ∀ c ∈ T, 0 < ℓ c) (hx : 0 < ℓ z) : ∀ c ∈ rep x y z T, 0 < ℓ c := fun c hc => by rcases rep_mem T c hc with rfl | hc; exacts [hx, h c hc]
lemma rep_removed {T : List σ} (h : ∀ c ∈ T, 0 < ℓ c) (hx : 0 < ℓ z) (a : ℤ) : (cu ℓ a T \ cu ℓ a (rep x y z T)).card = cnt x y T := by
  have h1 := card_sdiff_add_card_eq_card (rep_cu hz T a)
  rw [cu_card h, cu_card (rep_pos hz h hx)] at h1
  have := rep_len (x := x) (y := y) (z := z) T; omega
/-- the scan from the left finds a largest set of disjoint matches -/
lemma cnt_max {T : List σ} (h : ∀ c ∈ T, 0 < ℓ c) (hx : 0 < ℓ z) (a : ℤ) (D : Finset ℤ) (hD : ∀ b ∈ D, ∃ p q, Tok ℓ a T p b x ∧ Tok ℓ a T b q y) (nd : ∀ b ∈ D, ∀ b' ∈ D, ¬ Adj (cu ℓ a T : Set ℤ) b b') : D.card ≤ cnt x y T := by
  classical
  rw [← rep_removed hz h hx a]
  have ex : ∀ b ∈ D, ∃ e, e ∈ cu ℓ a T \ cu ℓ a (rep x y z T) ∧ (e = b ∨ Adj (cu ℓ a T : Set ℤ) e b) := by
    intro b hb
    obtain ⟨p, q, h1, h2⟩ := hD b hb
    have A := tok_adj h h1
    by_cases hh : b ∈ cu ℓ a (rep x y z T)
    · refine ⟨p, mem_sdiff.2 ⟨mem_coe.1 A.1, fun hp => ?_⟩, Or.inr A⟩
      exact ((rep_step hz T h a b (mem_coe.1 A.2.1)).2 ⟨⟨p, q, h1, h2⟩, fun p' c hc => by rw [(tok_adj h hc).left A]; exact hp⟩) hh
    · exact ⟨b, mem_sdiff.2 ⟨mem_coe.1 A.2.1, hh⟩, Or.inl rfl⟩
  choose! e he he2 using ex
  refine card_le_card_of_injOn e (fun b hb => he b hb) fun b hb b' hb' hh => ?_
  have hh : e b = e b' := hh
  rcases he2 b hb with h1 | h1 <;> rcases he2 b' hb' with h2 | h2
  · rw [← h1, ← h2, hh]
  · rw [← hh, h1] at h2; exact absurd h2 (nd b hb b' hb')
  · rw [hh, h2] at h1; exact absurd h1 (nd b' hb' b hb)
  · rw [hh] at h1; exact h1.right h2
end
lemma cnt_map {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] (g : σ → τ) (hg : Function.Injective g) (x y : σ) (T : List σ) : cnt (g x) (g y) (T.map g) = cnt x y T := by
  fun_induction cnt x y T with
  | case1 => rfl
  | case2 => rfl
  | case3 a b t hh ih => obtain ⟨rfl, rfl⟩ := hh; simp [cnt, ih]
  | case4 a b t hh ih =>
    rw [List.map_cons, List.map_cons, cnt, if_neg (fun h => hh ⟨hg h.1, hg h.2⟩), ← List.map_cons, ih]
lemma tok_map {σ τ : Type*} (ℓ : σ → ℤ) (ℓ' : τ → ℤ) (g : σ → τ) (e : ∀ z, ℓ' (g z) = ℓ z) (T : List σ) : ∀ {a p q : ℤ} {z : σ}, Tok ℓ a T p q z → Tok ℓ' a (T.map g) p q (g z) := by
  induction T with
  | nil => intro a p q z h; exact h.elim
  | cons c T ih =>
    intro a p q z h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact Or.inl ⟨rfl, by rw [e], rfl⟩
    · exact Or.inr (by rw [e]; exact ih h)
lemma cu_map {σ τ : Type*} (ℓ : σ → ℤ) (ℓ' : τ → ℤ) (g : σ → τ) (e : ∀ z, ℓ' (g z) = ℓ z) (T : List σ) : ∀ a, cu ℓ' a (T.map g) = cu ℓ a T := by
  induction T with
  | nil => intro a; rfl
  | cons c T ih => intro a; rw [List.map_cons, cu, cu, e, ih]
lemma cnt_max' {σ : Type*} [DecidableEq σ] {ℓ : σ → ℤ} {x y : σ} {T : List σ} (h : ∀ c ∈ T, 0 < ℓ c) (a : ℤ) (D : Finset ℤ) (hD : ∀ b ∈ D, ∃ p q, Tok ℓ a T p b x ∧ Tok ℓ a T b q y) (nd : ∀ b ∈ D, ∀ b' ∈ D, ¬ Adj (cu ℓ a T : Set ℤ) b b') : D.card ≤ cnt x y T := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simp
  obtain ⟨p, q, h1, h2⟩ := hD b hb
  have px := h x (tok_ge h h1).2.2.2; have py := h y (tok_ge h h2).2.2.2
  obtain ⟨ℓ', hℓ⟩ : ∃ ℓ' : Option σ → ℤ, ℓ' = fun o => o.elim (ℓ x + ℓ y) ℓ := ⟨_, rfl⟩
  have e : ∀ z, ℓ' (some z) = ℓ z := fun z => by rw [hℓ]; rfl
  have hz : ℓ' none = ℓ' (some x) + ℓ' (some y) := by rw [e, e, hℓ]; rfl
  rw [← cnt_map some (Option.some_injective _)]
  refine cnt_max (ℓ := ℓ') (z := none) hz (fun c hc => ?_) (by rw [hz, e, e]; omega) a D (fun b hb => ?_) (by rw [cu_map ℓ ℓ' some e]; exact nd)
  · rw [List.mem_map] at hc; obtain ⟨c, hc, rfl⟩ := hc; rw [e]; exact h c hc
  · obtain ⟨p, q, h1, h2⟩ := hD b hb; exact ⟨p, q, tok_map ℓ ℓ' some e T h1, tok_map ℓ ℓ' some e T h2⟩
end RP
