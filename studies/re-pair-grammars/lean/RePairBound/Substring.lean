import RePairBound.AllPowers

/-! The rule that replaces a most frequent substring. Re-Pair can do the same in single pair steps (Theorem 4 of paper 4). -/

open Finset
set_option linter.all false
namespace RP
variable {σ : Type*} [DecidableEq σ]
/-- replace the block `P` by `z`, disjoint matches from the left; the last argument bounds the work and is the length of the word -/
def srep (P : List σ) (z : σ) : ℕ → List σ → List σ
  | 0, T => T
  | _+1, [] => []
  | m+1, a :: t => if P <+: a :: t then z :: srep P z m ((a :: t).drop P.length) else a :: srep P z m t
/-- the number of matches found by that scan -/
def scnt (P : List σ) : ℕ → List σ → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | m+1, a :: t => if P <+: a :: t then scnt P m ((a :: t).drop P.length) + 1 else scnt P m t
/-- replacement and number of matches in the whole word -/
def blockRep (P : List σ) (z : σ) (T : List σ) : List σ := srep P z T.length T
def blockCnt (P : List σ) (T : List σ) : ℕ := scnt P T.length T
/-- the matches cut the word into gaps -/
lemma srep_gaps {P : List σ} (hP : P ≠ []) (z : σ) : ∀ (m : ℕ) (T : List σ), T.length ≤ m → ∃ (A : List σ) (gs : List (List σ)),
    gs.length = scnt P m T ∧ T = A ++ gs.flatMap (fun g => P ++ g) ∧ srep P z m T = A ++ gs.flatMap (fun g => z :: g) := by
  have hl : 0 < P.length := List.length_pos_iff.2 hP
  intro m
  induction m with
  | zero => intro T h; exact ⟨T, [], rfl, by simp, by simp [srep]⟩
  | succ m ih =>
    intro T h
    match T, h with
    | [], h => exact ⟨[], [], rfl, by simp, by simp [srep]⟩
    | a :: t, h =>
      rw [List.length_cons] at h
      by_cases c : P <+: a :: t
      · obtain ⟨A, gs, h1, h2, h3⟩ := ih ((a :: t).drop P.length) (by rw [List.length_drop, List.length_cons]; omega)
        refine ⟨[], A :: gs, by simp [scnt, c, h1], ?_, ?_⟩
        · rw [List.nil_append, List.flatMap_cons, List.append_assoc, ← h2]; exact (List.prefix_append_drop c)
        · rw [srep, if_pos c, h3]; simp
      · obtain ⟨A, gs, h1, h2, h3⟩ := ih t (by omega)
        exact ⟨a :: A, gs, by simp [scnt, c, h1], by rw [List.cons_append, ← h2], by rw [srep, if_neg c, h3, List.cons_append]⟩
/-- for two letters this is the count of Re-Pair -/
lemma scnt_pair (x y : σ) : ∀ (m : ℕ) (T : List σ), T.length ≤ m → scnt [x, y] m T = cnt x y T := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T h
    match m, T, h with
    | 0, [], _ => rfl
    | m+1, [], _ => rfl
    | m+1, [a], h => 
      have : ¬ [x, y] <+: [a] := fun c => by have := c.length_le; simp at this
      rw [scnt, if_neg this]; cases m <;> rfl
    | m+1, a :: b :: t, h =>
      simp only [List.length_cons] at h
      have e : ([x, y] <+: a :: b :: t) ↔ (a = x ∧ b = y) := by
        simp only [List.cons_prefix_cons, List.nil_prefix, and_true]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
      rw [scnt, cnt]
      by_cases c : a = x ∧ b = y
      · rw [if_pos (e.2 c), if_pos c]; congr 1; exact ih m (by omega) t (by omega)
      · rw [if_neg (fun h => c (e.1 h)), if_neg c]; exact ih m (by omega) (b :: t) (by simp only [List.length_cons]; omega)
lemma srep_pair (x y z : σ) : ∀ (m : ℕ) (T : List σ), T.length ≤ m → srep [x, y] z m T = rep x y z T := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T h
    match m, T, h with
    | 0, [], _ => rfl
    | m+1, [], _ => rfl
    | m+1, [a], h => 
      have : ¬ [x, y] <+: [a] := fun c => by have := c.length_le; simp at this
      rw [srep, if_neg this]; cases m <;> rfl
    | m+1, a :: b :: t, h =>
      simp only [List.length_cons] at h
      have e : ([x, y] <+: a :: b :: t) ↔ (a = x ∧ b = y) := by
        simp only [List.cons_prefix_cons, List.nil_prefix, and_true]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
      rw [srep, rep]
      by_cases c : a = x ∧ b = y
      · rw [if_pos (e.2 c), if_pos c]; congr 1; exact ih m (by omega) t (by omega)
      · rw [if_neg (fun h => c (e.1 h)), if_neg c]; congr 1; exact ih m (by omega) (b :: t) (by simp only [List.length_cons]; omega)
lemma blockCnt_pair (x y : σ) (T : List σ) : blockCnt [x, y] T = cnt x y T := scnt_pair x y _ T le_rfl
/-- one letter in front changes the count by at most one, and never lowers it -/
lemma cnt_cons (u v a : σ) (T : List σ) : cnt u v T ≤ cnt u v (a :: T) ∧ cnt u v (a :: T) ≤ cnt u v T + 1 := by
  induction hn : T.length using Nat.strong_induction_on generalizing a T with
  | _ n ih =>
    match T, hn with
    | [], _ => simp [cnt]
    | b :: t, hn =>
      rw [List.length_cons] at hn
      have h1 := ih t.length (by omega) b t rfl
      rw [cnt]; split_ifs with c
      · omega
      · omega
lemma cnt_app (u v : σ) (B : List σ) : ∀ (n : ℕ) (A : List σ), A.length ≤ n → cnt u v A + cnt u v B ≤ cnt u v (A ++ B) := by
  intro n
  induction n with
  | zero => intro A h; obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); simp [cnt]
  | succ n ih =>
    intro A h
    match A, h with
    | [], _ => simp [cnt]
    | [a], _ => have := (cnt_cons u v a B).1; simpa [cnt] using this
    | a :: b :: A, h =>
      simp only [List.length_cons] at h
      have h1 := ih A (by omega); have h2 := ih (b :: A) (by simp only [List.length_cons]; omega)
      simp only [List.cons_append] at h2 ⊢
      rw [cnt, cnt]; split_ifs with c <;> omega
/-- a match of two different letters in the middle of a word -/
lemma cnt_mid {u v : σ} (uv : u ≠ v) (B : List σ) : ∀ (n : ℕ) (A : List σ), A.length ≤ n → cnt u v (A ++ [u]) + 1 + cnt u v B ≤ cnt u v (A ++ u :: v :: B) := by
  intro n
  induction n with
  | zero => intro A h; obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); simp [cnt]; omega
  | succ n ih =>
    intro A h
    match A, h with
    | [], _ => simp [cnt]; omega
    | [a], _ =>
      have c : ¬ (a = u ∧ u = v) := fun h => uv h.2
      simp [cnt, uv]; omega
    | a :: b :: A, h =>
      simp only [List.length_cons] at h
      have h1 := ih A (by omega); have h2 := ih (b :: A) (by simp only [List.length_cons]; omega)
      simp only [List.cons_append] at h2 ⊢
      rw [cnt, cnt]; split_ifs with c <;> omega
/-- the scan passes a word without matches -/
lemma rep_mid {u v z : σ} (B : List σ) : ∀ (A : List σ), cnt u v (A ++ [u]) = 0 → rep u v z (A ++ u :: v :: B) = A ++ z :: rep u v z B ∧ cnt u v (A ++ u :: v :: B) = cnt u v B + 1
  | [], _ => by simp [rep, cnt]
  | [a], h => by
    simp only [List.cons_append, List.nil_append] at h ⊢
    have c : ¬ (a = u ∧ u = v) := fun c => by simp [cnt, c] at h
    simp [rep, cnt, c]
  | a :: b :: A, h => by
    simp only [List.cons_append] at h ⊢
    have c : ¬ (a = u ∧ b = v) := fun c => by simp [cnt, c] at h
    rw [cnt, if_neg c] at h
    have := rep_mid (z := z) B (b :: A) (by simpa using h)
    simp only [List.cons_append] at this
    rw [rep, cnt, if_neg c, if_neg c, this.1, this.2]; exact ⟨rfl, rfl⟩
lemma rep_none {u v z : σ} (T : List σ) : cnt u v T = 0 → rep u v z T = T := by
  fun_induction cnt u v T with
  | case1 => intro _; rfl
  | case2 => intro _; rfl
  | case3 a b t c ih => intro h; omega
  | case4 a b t c ih => intro h; rw [rep, if_neg c, ih h]
/-- if a pair of different letters sits in every copy of a block and has no more matches than there are copies, the scan replaces it in the copies and nowhere else -/
lemma pieces {u v : σ} (z : σ) (uv : u ≠ v) (L R : List σ) : ∀ (gs : List (List σ)) (A : List σ),
    gs.length ≤ cnt u v (A ++ gs.flatMap fun g => L ++ u :: v :: (R ++ g)) ∧ (cnt u v (A ++ gs.flatMap fun g => L ++ u :: v :: (R ++ g)) ≤ gs.length →
      rep u v z (A ++ gs.flatMap fun g => L ++ u :: v :: (R ++ g)) = A ++ gs.flatMap fun g => L ++ z :: (R ++ g)) := by
  intro gs
  induction gs with
  | nil => intro A; refine ⟨Nat.zero_le _, fun h => ?_⟩; simp only [List.flatMap_nil, List.append_nil, List.length_nil] at h ⊢; exact rep_none _ (by omega)
  | cons g gs ih =>
    intro A
    obtain ⟨i1, i2⟩ := ih (R ++ g)
    have e : A ++ (g :: gs).flatMap (fun g => L ++ u :: v :: (R ++ g)) = (A ++ L) ++ u :: v :: ((R ++ g) ++ gs.flatMap fun g => L ++ u :: v :: (R ++ g)) := by simp
    have m := cnt_mid uv ((R ++ g) ++ gs.flatMap fun g => L ++ u :: v :: (R ++ g)) _ (A ++ L) le_rfl
    rw [e, List.length_cons]
    refine ⟨by omega, fun h => ?_⟩
    rw [(rep_mid _ (A ++ L) (by omega)).1, i2 (by omega)]; simp
/-- the block of three equal letters -/
lemma pieces3 (a z : σ) : ∀ (gs : List (List σ)) (A : List σ),
    gs.length ≤ cnt a a (A ++ gs.flatMap fun g => a :: a :: a :: g) ∧ (cnt a a (A ++ gs.flatMap fun g => a :: a :: a :: g) ≤ gs.length →
      rep a a z (A ++ gs.flatMap fun g => a :: a :: a :: g) = A ++ gs.flatMap fun g => z :: a :: g) := by
  intro gs
  induction gs with
  | nil => intro A; refine ⟨Nat.zero_le _, fun h => ?_⟩; simp only [List.flatMap_nil, List.append_nil, List.length_nil] at h ⊢; exact rep_none _ (by omega)
  | cons g gs ih =>
    intro A
    obtain ⟨i1, i2⟩ := ih (a :: g)
    obtain ⟨j1, _⟩ := ih g
    have e : A ++ (g :: gs).flatMap (fun g => a :: a :: a :: g) = A ++ a :: a :: ((a :: g) ++ gs.flatMap fun g => a :: a :: a :: g) := by simp
    have m := cnt_app a a (a :: a :: (g ++ gs.flatMap fun g => a :: a :: a :: g)) _ (A ++ [a]) le_rfl
    have e2 : (A ++ [a]) ++ a :: a :: (g ++ gs.flatMap fun g => a :: a :: a :: g) = A ++ a :: a :: ((a :: g) ++ gs.flatMap fun g => a :: a :: a :: g) := by simp
    have e3 : cnt a a (a :: a :: (g ++ gs.flatMap fun g => a :: a :: a :: g)) = cnt a a (g ++ gs.flatMap fun g => a :: a :: a :: g) + 1 := by simp [cnt]
    rw [e2, e3] at m
    rw [e, List.length_cons]
    refine ⟨by omega, fun h => ?_⟩
    have r := rep_mid (z := z) ((a :: g) ++ gs.flatMap fun g => a :: a :: a :: g) A (u := a) (v := a) (by omega)
    rw [r.1, i2 (by omega)]; simp
/-- four equal letters in every copy give two matches each -/
lemma pieces4 (a : σ) (R : List σ) : ∀ (gs : List (List σ)) (A : List σ), 2 * gs.length ≤ cnt a a (A ++ gs.flatMap fun g => a :: a :: a :: a :: (R ++ g)) := by
  intro gs
  induction gs with
  | nil => intro A; simp
  | cons g gs ih =>
    intro A
    have e : A ++ (g :: gs).flatMap (fun g => a :: a :: a :: a :: (R ++ g)) = A ++ a :: a :: a :: a :: ((R ++ g) ++ gs.flatMap fun g => a :: a :: a :: a :: (R ++ g)) := by simp
    have m := cnt_app a a (a :: a :: a :: a :: ((R ++ g) ++ gs.flatMap fun g => a :: a :: a :: a :: (R ++ g))) _ A le_rfl
    have e3 : cnt a a (a :: a :: a :: a :: ((R ++ g) ++ gs.flatMap fun g => a :: a :: a :: a :: (R ++ g))) = cnt a a ((R ++ g) ++ gs.flatMap fun g => a :: a :: a :: a :: (R ++ g)) + 2 := by simp [cnt]
    have := ih (R ++ g)
    rw [e, List.length_cons]; omega
lemma split_or_const : ∀ (P : List σ), (∃ L u v R, P = L ++ u :: v :: R ∧ u ≠ v) ∨ ∀ a ∈ P, ∀ b ∈ P, a = b
  | [] => Or.inr (by simp)
  | [a] => Or.inr (by simp)
  | a :: b :: t => by
    by_cases c : a = b
    · subst c
      rcases split_or_const (a :: t) with ⟨L, u, v, R, h, uv⟩ | h
      · exact Or.inl ⟨a :: L, u, v, R, by rw [h]; rfl, uv⟩
      · right; intro x hx y hy
        exact h x (by simpa using hx) y (by simpa using hy)
    · exact Or.inl ⟨[], a, b, t, rfl, c⟩
/-- renaming -/
lemma rep_ren {τ : Type*} [DecidableEq τ] {S : Set σ} {f f' : σ → τ} (hf : Set.InjOn f S) (h' : ∀ a ∈ S, f' a = f a) {x y z : σ} (hx : x ∈ S) (hy : y ∈ S) (T : List σ) (hT : ∀ a ∈ T, a ∈ S) :
    rep (f x) (f y) (f' z) (T.map f) = (rep x y z T).map f' ∧ cnt (f x) (f y) (T.map f) = cnt x y T := by
  fun_induction rep x y z T with
  | case1 => exact ⟨rfl, rfl⟩
  | case2 a => exact ⟨by simp [rep, h' a (hT a (by simp))], rfl⟩
  | case3 a b t c ih =>
    obtain ⟨rfl, rfl⟩ := c
    have := ih fun c hc => hT c (by simp [hc])
    simp only [List.map_cons, rep, cnt, and_self, if_true, this.1, this.2]
  | case4 a b t c ih =>
    have := ih fun c hc => hT c (List.mem_cons_of_mem _ hc)
    have c' : ¬ (f a = f x ∧ f b = f y) := fun h => c ⟨hf (hT a (by simp)) hx h.1, hf (hT b (by simp)) hy h.2⟩
    simp only [List.map_cons] at this ⊢
    rw [rep, if_neg c', cnt, if_neg c', this.1, this.2, h' a (hT a (by simp))]; exact ⟨rfl, by rw [cnt, if_neg c]⟩
variable {α : Type*} [DecidableEq α]
/-- the number that Re-Pair will use next is new -/
lemma RePair.fresh {s : List α} {t : ℕ} {T : List (α ⊕ ℕ)} (h : RePair s t T) : ∀ i, Sum.inr i ∈ T → i < t := by
  induction h with
  | start => intro i hi; simp at hi
  | step x y _ _ _ ih =>
    intro i hi
    rcases rep_mem _ _ hi with c | c
    · have := Sum.inr.inj c; omega
    · have := ih i c; omega
/-- the largest number of matches never grows -/
lemma RePair.mono {s : List α} (s0 : s ≠ []) {t : ℕ} {T : List (α ⊕ ℕ)} (h : RePair s t T) {x y : α ⊕ ℕ} (h1 : 1 ≤ cnt x y T) (hm : ∀ u v, cnt u v T ≤ cnt x y T) :
    ∀ u v, cnt u v (rep x y (Sum.inr t) T) ≤ cnt x y T := by
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = rep x y (Sum.inr t) T := ⟨_, rfl⟩
  rw [← hT1]
  intro u0 v0
  by_contra hlt
  push Not at hlt
  classical
  obtain ⟨u, v, huv⟩ := Nat.findGreatest_spec (P := fun m => ∃ x y, cnt x y T1 = m) (cnt_le u0 v0 T1) ⟨u0, v0, rfl⟩
  have mx : ∀ a b, cnt a b T1 ≤ cnt u v T1 := fun a b => by
    rw [huv]; exact Nat.le_findGreatest (P := fun m => ∃ x y, cnt x y T1 = m) (cnt_le a b _) ⟨a, b, rfl⟩
  have big := hlt.trans_le (mx u0 v0)
  obtain ⟨g0, e0⟩ := h.hist
  obtain ⟨g1, e1, e2⟩ := g0.ext x y (by rw [e0]; exact h1) (by rw [e0]; exact hm)
  rw [e0, ← hT1] at e2
  obtain ⟨g2, e3, e4⟩ := g1.ext u v (by rw [e2]; omega) (by rw [e2]; exact mx)
  have E1 : g2.T (t+1) = T1 := by rw [e3 _ le_rfl, e2]
  have E0 : g2.T t = T := by rw [e3 _ (Nat.le_succ t), e1 _ le_rfl, e0]
  obtain ⟨H, hH⟩ := g2.run s0
  have crd : ∀ r < t+2, H.f r = cnt (g2.x r) (g2.y r) (g2.T r) := by
    intro r hr
    have P0 := g2.pos r hr.le
    have m := cnt_mem _ (g2.p1 r hr)
    have hz : 0 < g2.l (Sum.inr r) := by rw [g2.l_new hr]; have := P0 _ m.1; have := P0 _ m.2; omega
    unfold Run.f; rw [hH, hH]; unfold Hist.C; rw [g2.st r hr]; exact rep_removed (g2.l_new hr) P0 hz 0
  have f1 : cnt u v T1 ≤ H.f (t+1) := by rw [crd _ (by omega), ← E1]; exact g2.mx (t+1) (by omega) u v
  have f0 : H.f t ≤ cnt x y T := by rw [crd _ (by omega), E0]; exact hm _ _
  have : H.f (t+1) ≤ H.f t := H.f_anti (Nat.le_succ t) (by omega : t+1 < t+2)
  omega
variable {s : List α} (s0 : s ≠ [])
include s0
/-- one legal step inside all copies of a block -/
lemma step_in {t : ℕ} {A : List (α ⊕ ℕ)} {gs : List (List (α ⊕ ℕ))} {L R : List (α ⊕ ℕ)} {u v : α ⊕ ℕ} (uv : u ≠ v) (h1 : 1 ≤ gs.length)
    (h : RePair s t (A ++ gs.flatMap fun g => L ++ u :: v :: (R ++ g))) (mx : ∀ a b, cnt a b (A ++ gs.flatMap fun g => L ++ u :: v :: (R ++ g)) ≤ gs.length) :
    RePair s (t+1) (A ++ gs.flatMap fun g => L ++ Sum.inr t :: (R ++ g)) ∧ ∀ a b, cnt a b (A ++ gs.flatMap fun g => L ++ Sum.inr t :: (R ++ g)) ≤ gs.length := by
  obtain ⟨p1, p2⟩ := pieces (Sum.inr t) uv L R gs A
  have e := p2 (mx u v)
  have c := le_antisymm (mx u v) p1
  have m := h.mono s0 (x := u) (y := v) (by omega) (fun a b => by rw [c]; exact mx a b)
  rw [e, c] at m
  have := RePair.step u v h (by omega) (fun a b => by rw [c]; exact mx a b)
  rw [e] at this; exact ⟨this, m⟩
/-- a new letter takes in the rest of its block, one neighbour in each step -/
lemma absorb {A : List (α ⊕ ℕ)} {gs : List (List (α ⊕ ℕ))} (h1 : 1 ≤ gs.length) : ∀ (n : ℕ) (L R : List (α ⊕ ℕ)) (t : ℕ) (z : α ⊕ ℕ), L.length + R.length = n → z ∉ L → z ∉ R → z ∉ A → (∀ g ∈ gs, z ∉ g) →
    RePair s t (A ++ gs.flatMap fun g => L ++ z :: (R ++ g)) → (∀ a b, cnt a b (A ++ gs.flatMap fun g => L ++ z :: (R ++ g)) ≤ gs.length) →
    ∃ z', z' ∉ A ∧ (∀ g ∈ gs, z' ∉ g) ∧ RePair s (t+n) (A ++ gs.flatMap fun g => z' :: g) := by
  obtain ⟨g0, hg0⟩ := List.exists_mem_of_length_pos h1
  intro n
  induction n with
  | zero =>
    intro L R t z hn _ _ zA zg h _
    obtain rfl := List.length_eq_zero_iff.1 (show L.length = 0 by omega); obtain rfl := List.length_eq_zero_iff.1 (show R.length = 0 by omega)
    exact ⟨z, zA, zg, by simpa using h⟩
  | succ n ih =>
    intro L R t z hn zL zR zA zg h mx
    have fr : ∀ W : List (α ⊕ ℕ), (∀ a ∈ W, a ∈ A ++ gs.flatMap fun g => L ++ z :: (R ++ g)) → Sum.inr t ∉ W := fun W hW c => (h.fresh t (hW _ c)).false
    have inP : ∀ a, a ∈ L ∨ a ∈ R → a ∈ A ++ gs.flatMap fun g => L ++ z :: (R ++ g) := fun a ha => by
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨g0, hg0, ?_⟩)
      rcases ha with ha | ha <;> simp [ha]
    have nA := fr A fun a ha => List.mem_append_left _ ha
    have ng : ∀ g ∈ gs, Sum.inr t ∉ g := fun g hg => fr g fun a ha => List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, by simp [ha]⟩)
    match R, hn, zR, h, mx, inP with
    | r :: R, hn, zR, h, mx, inP =>
      have nz : z ≠ r := fun c => zR (by simp [c])
      obtain ⟨k1, k2⟩ := step_in s0 (L := L) (R := R) nz h1 (by simpa using h) (by simpa using mx)
      obtain ⟨z', a1, a2, a3⟩ := ih L R (t+1) (Sum.inr t) (by simp only [List.length_cons] at hn; omega) (fun c => (h.fresh t (inP _ (Or.inl c))).false) (fun c => (h.fresh t (inP _ (Or.inr (List.mem_cons_of_mem _ c)))).false) nA ng k1 k2
      exact ⟨z', a1, a2, by rw [show t+(n+1) = t+1+n by ring]; exact a3⟩
    | [], hn, zR, h, mx, inP =>
      rcases List.eq_nil_or_concat L with rfl | ⟨L, l, rfl⟩
      · simp at hn
      · rw [List.concat_eq_append] at *
        have nz : l ≠ z := fun c => zL (by simp [c])
        obtain ⟨k1, k2⟩ := step_in s0 (L := L) (R := []) nz h1 (by simpa using h) (by simpa using mx)
        obtain ⟨z', a1, a2, a3⟩ := ih L [] (t+1) (Sum.inr t) (by simp at hn ⊢; omega) (fun c => (h.fresh t (inP _ (Or.inl (by simp [c])))).false) (by simp) nA ng k1 k2
        exact ⟨z', a1, a2, by rw [show t+(n+1) = t+1+n by ring]; exact a3⟩
/-- **A block step is a chain of legal pair steps**, if the block has more than two letters. -/
lemma block_in {t : ℕ} {A P : List (α ⊕ ℕ)} {gs : List (List (α ⊕ ℕ))} (h1 : 1 ≤ gs.length) (hP : 3 ≤ P.length)
    (h : RePair s t (A ++ gs.flatMap fun g => P ++ g)) (mx : ∀ a b, cnt a b (A ++ gs.flatMap fun g => P ++ g) ≤ gs.length) :
    ∃ z', z' ∉ A ∧ (∀ g ∈ gs, z' ∉ g) ∧ RePair s (t+(P.length-1)) (A ++ gs.flatMap fun g => z' :: g) := by
  obtain ⟨g0, hg0⟩ := List.exists_mem_of_length_pos h1
  have inP : ∀ a, a ∈ P → a ∈ A ++ gs.flatMap fun g => P ++ g := fun a ha => List.mem_append_right _ (List.mem_flatMap.2 ⟨g0, hg0, by simp [ha]⟩)
  have nP : Sum.inr t ∉ P := fun c => (h.fresh t (inP _ c)).false
  have nA : Sum.inr t ∉ A := fun c => (h.fresh t (List.mem_append_left _ c)).false
  have ng : ∀ g ∈ gs, Sum.inr t ∉ g := fun g hg c => (h.fresh t (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, by simp [c]⟩))).false
  rcases split_or_const P with ⟨L, u, v, R, rfl, uv⟩ | hc
  · obtain ⟨k1, k2⟩ := step_in s0 (L := L) (R := R) uv h1 (by simpa using h) (by simpa using mx)
    obtain ⟨z', a1, a2, a3⟩ := absorb s0 h1 _ L R (t+1) (Sum.inr t) rfl (fun c => nP (by simp [c])) (fun c => nP (by simp [c])) nA ng k1 k2
    refine ⟨z', a1, a2, ?_⟩
    rw [show t + ((L ++ u :: v :: R).length - 1) = t+1+(L.length + R.length) by simp only [List.length_append, List.length_cons]; omega]; exact a3
  · match P, hP, hc, h, mx, nP with
    | [a, b, c], _, hc, h, mx, nP =>
      obtain rfl := hc a (by simp) b (by simp); obtain rfl := hc a (by simp) c (by simp)
      simp only [List.cons_append, List.nil_append] at h mx
      obtain ⟨p1, p2⟩ := pieces3 a (Sum.inr t) gs A
      have e := p2 (mx a a); have c := le_antisymm (mx a a) p1
      have m := h.mono s0 (x := a) (y := a) (by omega) (fun a b => by rw [c]; exact mx a b)
      have k := RePair.step a a h (by omega) (fun a b => by rw [c]; exact mx a b)
      rw [e] at k; rw [e, c] at m
      have na : (Sum.inr t : α ⊕ ℕ) ≠ a := fun c => nP (by simp [c])
      obtain ⟨z', a1, a2, a3⟩ := absorb s0 h1 1 [] [a] (t+1) (Sum.inr t) rfl (by simp) (by simpa using na) nA ng (by simpa using k) (by simpa using m)
      exact ⟨z', a1, a2, by simpa using a3⟩
    | a :: b :: c :: d :: R, _, hc, h, mx, nP =>
      obtain rfl := hc a (by simp) b (by simp); obtain rfl := hc a (by simp) c (by simp); obtain rfl := hc a (by simp) d (by simp)
      have := pieces4 a R gs A; have := mx a a
      simp only [List.cons_append] at this; omega
omit s0
/-- **Replacing a most frequent substring.** `Block s m T`: the word `s` has become the row `T`, and the rules made so far have `m` letters in total.
In every step a block `P` of at least two letters is chosen that has the largest number of disjoint matches, where all blocks of at least two letters compete, and ties are free. The block is replaced in one scan from the left by a letter that does not occur. -/
inductive Block (s : List α) : ℕ → List (α ⊕ ℕ) → Prop
  | start : Block s 0 (s.map Sum.inl)
  | step {m : ℕ} {T : List (α ⊕ ℕ)} (P : List (α ⊕ ℕ)) (z : α ⊕ ℕ) : Block s m T → 2 ≤ P.length → 1 ≤ blockCnt P T → (∀ Q, 2 ≤ Q.length → blockCnt Q T ≤ blockCnt P T) → z ∉ T →
      Block s (m + P.length) (blockRep P z T)
include s0
/-- **Re-Pair does the same**, up to names, and its output is not smaller. -/
theorem Block.sim {m : ℕ} {T : List (α ⊕ ℕ)} (h : Block s m T) : ∃ (t : ℕ) (f : α ⊕ ℕ → α ⊕ ℕ), RePair s t (T.map f) ∧ Set.InjOn f {a | a ∈ T} ∧ m ≤ 2 * t := by
  induction h with
  | start => exact ⟨0, id, by simpa using RePair.start, Set.injOn_id _, le_rfl⟩
  | @step m T P z _ hP h1 mx hz ih =>
    obtain ⟨t, f, hr, hf, hm⟩ := ih
    -- all pairs of the renamed word
    have mx' : ∀ a b, cnt a b (T.map f) ≤ blockCnt P T := by
      intro a b
      by_cases c : 1 ≤ cnt a b (T.map f)
      · obtain ⟨c1, c2⟩ := cnt_mem _ c
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 c1; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 c2
        rw [(rep_ren hf (fun _ _ => rfl) (z := a) ha hb T fun _ h => h).2, ← blockCnt_pair]; exact mx _ (by simp)
      · omega
    have new : ∀ z', z' ∉ T.map f → Set.InjOn (fun a => if a = z then z' else f a) (insert z {a | a ∈ T}) := by
      intro z' hz' a ha b hb e
      simp only at e
      split_ifs at e with c1 c2 c2
      · rw [c1, c2]
      · exact absurd (e ▸ List.mem_map_of_mem (hb.resolve_left c2)) hz'
      · exact absurd (e ▸ List.mem_map_of_mem (ha.resolve_left c1)) hz'
      · exact hf (ha.resolve_left c1) (hb.resolve_left c2) e
    have keep : ∀ z', ∀ a ∈ {a | a ∈ T}, (fun a => if a = z then z' else f a) a = f a := fun z' a ha => by
      simp only; rw [if_neg]; rintro rfl; exact hz ha
    match P, hP, h1, mx, mx' with
    | [x, y], _, h1, mx, mx' =>
      rw [blockCnt_pair] at h1 mx'
      obtain ⟨hx, hy⟩ := cnt_mem _ h1
      obtain ⟨r1, r2⟩ := rep_ren hf (keep (Sum.inr t)) (z := z) hx hy T fun _ h => h
      rw [if_pos rfl] at r1
      have e : blockRep [x, y] z T = rep x y z T := srep_pair x y z _ T le_rfl
      refine ⟨t+1, fun a => if a = z then Sum.inr t else f a, ?_, ?_, by simp only [List.length_cons, List.length_nil]; omega⟩
      · rw [e, ← r1]; exact RePair.step _ _ hr (by rw [r2]; exact h1) (fun u v => by rw [r2]; exact mx' u v)
      · rw [e]; exact (new _ fun c => (hr.fresh t c).false).mono fun a ha => by
          rcases rep_mem _ _ ha with c | c
          · exact Or.inl c
          · exact Or.inr c
    | x :: y :: w :: P, _, h1, mx, mx' =>
      obtain ⟨P', hP'⟩ : ∃ P', P' = x :: y :: w :: P := ⟨_, rfl⟩
      rw [← hP'] at h1 mx' ⊢
      obtain ⟨A, gs, e1, e2, e3⟩ := srep_gaps (P := P') (by rw [hP']; simp) z T.length T le_rfl
      change gs.length = blockCnt P' T at e1; change blockRep P' z T = _ at e3
      have e4 : T.map f = A.map f ++ (gs.map (List.map f)).flatMap fun g => P'.map f ++ g := by
        conv_lhs => rw [e2]
        simp [List.map_flatMap, List.flatMap_map]
      have inA : ∀ a ∈ A, a ∈ T := fun a ha => by rw [e2]; exact List.mem_append_left _ ha
      have ing : ∀ g ∈ gs, ∀ a ∈ g, a ∈ T := fun g hg a ha => by rw [e2]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, List.mem_append_right _ ha⟩)
      obtain ⟨z', a1, a2, a3⟩ := block_in s0 (A := A.map f) (P := P'.map f) (gs := gs.map (List.map f)) (by rw [List.length_map, e1]; exact h1) (by rw [List.length_map, hP']; simp) (e4 ▸ hr) (by rw [← e4, List.length_map, e1]; exact mx')
      have neA : ∀ a ∈ A, a ≠ z := fun a ha c => hz (c ▸ inA a ha)
      have neg : ∀ g ∈ gs, ∀ a ∈ g, a ≠ z := fun g hg a ha c => hz (c ▸ ing g hg a ha)
      refine ⟨t + ((P'.map f).length - 1), fun a => if a = z then z' else f a, ?_, ?_, by rw [List.length_map, hP']; simp only [List.length_cons]; omega⟩
      · convert a3 using 1
        rw [e3, List.map_append, List.map_flatMap, List.flatMap_map]
        congr 1
        · exact List.map_congr_left fun a ha => by simp [neA a ha]
        · refine List.flatMap_congr fun g hg => ?_
          rw [List.map_cons, if_pos rfl]; congr 1
          exact List.map_congr_left fun a ha => by simp [neg g hg a ha]
      · rw [e3]
        intro a ha b hb e
        have cl : ∀ a ∈ A ++ gs.flatMap (fun g => z :: g), a ≠ z → f a ≠ z' ∧ a ∈ T := by
          intro a ha hne
          rcases List.mem_append.1 ha with c | c
          · exact ⟨fun h => a1 (h ▸ List.mem_map_of_mem c), inA a c⟩
          · obtain ⟨g, hg, c⟩ := List.mem_flatMap.1 c
            have c := (List.mem_cons.1 c).resolve_left hne
            exact ⟨fun h => a2 _ (List.mem_map_of_mem hg) (h ▸ List.mem_map_of_mem c), ing g hg a c⟩
        simp only at e
        split_ifs at e with c1 c2 c2
        · rw [c1, c2]
        · exact absurd e.symm (cl b hb c2).1
        · exact absurd e (cl a ha c1).1
        · exact hf (cl a ha c1).2 (cl b hb c2).2 e
/-- the final word of the substring rule is a final word of Re-Pair, up to names -/
theorem Block.out {m : ℕ} {T : List (α ⊕ ℕ)} (h : Block s m T) (stop : ∀ P, 2 ≤ P.length → blockCnt P T ≤ 1) :
    ∃ (t : ℕ) (T' : List (α ⊕ ℕ)), RePair s t T' ∧ (∀ u v, cnt u v T' ≤ 1) ∧ m + T.length ≤ 2 * t + T'.length := by
  obtain ⟨t, f, hr, hf, hm⟩ := h.sim s0
  refine ⟨t, T.map f, hr, fun a b => ?_, by rw [List.length_map]; omega⟩
  by_cases c : 1 ≤ cnt a b (T.map f)
  · obtain ⟨c1, c2⟩ := cnt_mem _ c
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 c1; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 c2
    rw [(rep_ren hf (fun _ _ => rfl) (z := a) ha hb T fun _ h => h).2, ← blockCnt_pair]; exact stop _ (by simp)
  · omega
omit s0
/-- **The exponent 1/3 for the rule that replaces a most frequent substring.** `m` is the total length of the rules and `T` the word that is left. -/
theorem block_third {s : List α} (s0 : s ≠ []) (g : Grammar α) (hg : g.exp g.start = s) {m : ℕ} {T : List (α ⊕ ℕ)} (hr : Block s m T) (stop : ∀ P, 2 ≤ P.length → blockCnt P T ≤ 1)
    {h : ℕ} (hh : ∀ v, g.rk v < h) :
    ((m + T.length : ℕ) : ℝ) ≤ 416201 * g.size * (s.length : ℝ)^(1/3:ℝ) * (Nat.log 2 s.length + 6 : ℝ)^(7/3:ℝ) * (h : ℝ)^(2/3:ℝ) := by
  obtain ⟨t, T', h1, h2, h3⟩ := hr.out s0 stop
  exact (Nat.cast_le.2 h3).trans (re_pair_third s0 g hg h1 h2 hh)
/-- the bounds for every power, for the same rule -/
theorem block_all (k : ℕ) : ∃ C : ℝ, ∀ (α : Type) [DecidableEq α] (s : List α) (_ : s ≠ []) (g : Grammar α) (_ : g.exp g.start = s) (m : ℕ) (T : List (α ⊕ ℕ)) (_ : Block s m T) (_ : ∀ P, 2 ≤ P.length → blockCnt P T ≤ 1)
    (h : ℕ) (_ : ∀ v, g.rk v < h), ((m + T.length : ℕ) : ℝ)^(k+1) ≤ C * s.length * g.size^(k*(k+1)/2) * (Nat.log 2 s.length + 6 : ℝ)^(k*(k+5)/2) * h^k := by
  obtain ⟨C, hC⟩ := re_pair_all k
  refine ⟨C, fun α _ s s0 g hg m T hr stop h hh => ?_⟩
  obtain ⟨t, T', h1, h2, h3⟩ := hr.out s0 stop
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 h3) _).trans (hC α s s0 g hg t T' h1 h2 h hh)
/-- there is always a run of this rule that stops -/
theorem block_stops (s : List α) : ∃ m T, Block s m T ∧ ∀ P, 2 ≤ P.length → blockCnt P T ≤ 1 := by
  have key : ∀ (n m : ℕ) (T : List (α ⊕ ℕ)), T.length ≤ n → Block s m T → ∃ m T, Block s m T ∧ ∀ P, 2 ≤ P.length → blockCnt P T ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro m T hT h
      obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hT)
      exact ⟨m, [], h, fun P _ => by simp [blockCnt, scnt]⟩
    | succ n ih =>
      intro m T hT h
      by_cases c : ∀ P, 2 ≤ P.length → blockCnt P T ≤ 1
      · exact ⟨m, T, h, c⟩
      push Not at c
      obtain ⟨P0, l0, c0⟩ := c
      classical
      have bd : ∀ P : List (α ⊕ ℕ), 2 ≤ P.length → blockCnt P T + (blockRep P (Sum.inr 0) T).length ≤ T.length := by
        intro P hP
        obtain ⟨A, gs, e1, e2, e3⟩ := srep_gaps (P := P) (by rintro rfl; simp at hP) (Sum.inr 0) T.length T le_rfl
        change gs.length = blockCnt P T at e1; change blockRep P _ T = _ at e3
        rw [← e1, e3]; conv_rhs => rw [e2]
        have : ∀ gs : List (List (α ⊕ ℕ)), gs.length + (gs.flatMap fun g => (Sum.inr 0 : α ⊕ ℕ) :: g).length ≤ (gs.flatMap fun g => P ++ g).length := by
          intro gs; induction gs with
          | nil => simp
          | cons g gs ih => simp only [List.flatMap_cons, List.length_cons, List.length_append] at ih ⊢; omega
        have := this gs
        rw [List.length_append, List.length_append]; omega
      obtain ⟨P, lP, hP⟩ := Nat.findGreatest_spec (P := fun m => ∃ P : List (α ⊕ ℕ), 2 ≤ P.length ∧ blockCnt P T = m) (show blockCnt P0 T ≤ T.length by have := bd P0 l0; omega) ⟨P0, l0, rfl⟩
      have mx : ∀ Q, 2 ≤ Q.length → blockCnt Q T ≤ blockCnt P T := fun Q hQ => by
        rw [hP]; exact Nat.le_findGreatest (P := fun m => ∃ P : List (α ⊕ ℕ), 2 ≤ P.length ∧ blockCnt P T = m) (by have := bd Q hQ; omega) ⟨Q, hQ, rfl⟩
      obtain ⟨z, hz⟩ := T.toFinset.exists_notMem
      have := mx P0 l0
      have len : ∀ y z : α ⊕ ℕ, (blockRep P y T).length = (blockRep P z T).length := by
        intro y z
        obtain ⟨m, hm⟩ : ∃ m, m = T.length := ⟨_, rfl⟩
        unfold blockRep; rw [← hm]; clear hm
        have : ∀ (m : ℕ) (T : List (α ⊕ ℕ)), (srep P y m T).length = (srep P z m T).length := by
          intro m; induction m with
          | zero => intro T; rfl
          | succ m ih => intro T; match T with
            | [] => rfl
            | a :: t => rw [srep, srep]; split_ifs <;> simp [ih]
        exact this m T
      exact ih _ _ (by have := bd P lP; rw [len z (Sum.inr 0)]; omega) (Block.step P z h lP (by omega) mx (by simpa using hz))
  exact key _ _ _ le_rfl Block.start
end RP
