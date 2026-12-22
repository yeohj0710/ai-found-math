import Grammar.Algo
import Grammar.Master2

/-! # The program, part 2: writing rules -/

namespace Grammar
open Enc

instance : Enc (ℕ ⊕ ℕ) := ⟨encSymbol⟩

theorem esz_inl (a : ℕ) : esz (Sum.inl a : ℕ ⊕ ℕ) = 2 * a + 3 := by
  show (Tree.node .nil (encNat a)).sz = _
  have : (encNat a).sz = 2 * a + 1 := esz_nat a
  simp only [Tree.sz, this]; omega
theorem esz_inr (a : ℕ) : esz (Sum.inr a : ℕ ⊕ ℕ) = 2 * a + 5 := by
  show (Tree.node (.node .nil .nil) (encNat a)).sz = _
  have : (encNat a).sz = 2 * a + 1 := esz_nat a
  simp only [Tree.sz, this]; omega

section
variable {α : Type} [Enc α]

@[fun_prop] theorem PT.inl {f : α → ℕ} (hf : PT f) : PT fun a => (Sum.inl (f a) : ℕ ⊕ ℕ) :=
  PT.cast _ (show PT fun a => (false, f a) by fun_prop) fun _ => rfl
@[fun_prop] theorem PT.inr {f : α → ℕ} (hf : PT f) : PT fun a => (Sum.inr (f a) : ℕ ⊕ ℕ) :=
  PT.cast _ (show PT fun a => (true, f a) by fun_prop) fun _ => rfl

theorem idxOf_beq {β : Type} (i1 i2 : BEq β) [h1 : @LawfulBEq β i1] [h2 : @LawfulBEq β i2] (x : β) (l : List β) :
    @List.idxOf β i1 x l = @List.idxOf β i2 x l := by
  have : i1 = i2 := by
    obtain ⟨f⟩ := i1; obtain ⟨g⟩ := i2
    congr 1; funext a b
    have a1 := @beq_iff_eq β ⟨f⟩ h1 a b
    have a2 := @beq_iff_eq β ⟨g⟩ h2 a b
    exact Bool.eq_iff_iff.2 (a1.trans a2.symm)
  subst this; rfl

@[fun_prop] theorem PT.symOf {S : α → St} {u : α → List ℕ} (hS : PT S) (hu : PT u) : PT fun a => Grammar.symOf (S a) (u a) :=
  (show PT fun a => _root_.cond (decide ((u a).length = 1)) (Sum.inl ((u a).headD 0) : ℕ ⊕ ℕ)
    (.inr (Grammar.idxB (u a) ((S a).map fun x => x.1))) by fun_prop).congr fun a => by
    unfold Grammar.symOf Grammar.idxB
    by_cases h : (u a).length = 1
    · simp [h]
    · simp only [h, decide_false, cond_false, if_false]
      congr 1; exact idxOf_beq _ _ _ _

@[fun_prop] theorem PT.shorter {d : α → List (ℕ ⊕ ℕ)} {l : α → List (List (ℕ ⊕ ℕ))} (hd : PT d) (hl : PT l) :
    PT fun a => Grammar.shorter (d a) (l a) := by
  refine (PT.foldl_add (g := fun _ (x : List (ℕ ⊕ ℕ)) s => _root_.cond (decide (x.length < s.length)) x s) hl hd
    (by fun_prop) ⟨fun a => esz (l a), hl.pb, fun a x hx s => ?_⟩).congr fun a => ?_
  · have := esz_mem hx
    cases decide (x.length < s.length) <;> simp only [cond_true, cond_false] <;> omega
  · unfold Grammar.shorter; congr 1; funext s x
    by_cases h : x.length < s.length <;> simp [h]

@[fun_prop] theorem PT.seg {w : α → List ℕ} {i j : α → ℕ} (hw : PT w) (hi : PT i) (hj : PT j) :
    PT fun a => Grammar.seg (w a) (i a) (j a) := by unfold Grammar.seg; fun_prop

@[fun_prop] theorem PT.isAv {S : α → St} {u : α → List ℕ} (hS : PT S) (hu : PT u) : PT fun a => Grammar.isAv (S a) (u a) :=
  (show PT fun a => decide ((u a).length = 1) || Grammar.memB (u a) ((S a).map fun x => x.1) by fun_prop).congr fun a => by
    rw [Bool.eq_iff_iff, isAv_iff]; simp [Grammar.memB, Av]

@[fun_prop] theorem PT.ent {S : α → St} {w : α → List ℕ} {t : α → List (List (ℕ ⊕ ℕ))} {i : α → ℕ} (hS : PT S) (hw : PT w)
    (ht : PT t) (hi : PT i) : PT fun a => Grammar.ent (S a) (w a) (t a) (i a) :=
  (show PT fun a => Grammar.shorter ((t a).getD (i a) [] ++ [Grammar.symOf (S a) (Grammar.seg (w a) (i a) (i a + 1))])
    ((List.range (i a)).flatMap fun j => _root_.cond (Grammar.isAv (S a) (Grammar.seg (w a) j (i a + 1)))
      [(t a).getD j [] ++ [Grammar.symOf (S a) (Grammar.seg (w a) j (i a + 1))]] []) by fun_prop).congr fun a => by
    unfold Grammar.ent; simp only [Bool.cond_eq_ite]

/-! ## Sizes -/

/-- codes of symbols with bounded numbers -/
theorem esz_syms {r : List (ℕ ⊕ ℕ)} {B : ℕ} (h : ∀ e ∈ r, esz e ≤ B) : esz r ≤ r.length * (B + 1) + 1 := by
  induction r with
  | nil => simp
  | cons e r ih =>
    have h1 := h e (by simp)
    have h2 := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [esz_cons, List.length_cons, Nat.succ_mul]; omega

theorem bt_size (S : St) (w : List ℕ) {i : ℕ} (hi : i ≤ w.length) :
    (bt S w i).length ≤ i ∧ ∀ e ∈ bt S w i, esz e ≤ esz w + 2 * S.length + 3 := by
  obtain ⟨h1, h2, -, h4⟩ := bt_spec S w i hi
  constructor
  · have := h4 ((w.take i).map fun a => [a]) (fun p hp => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp; exact Or.inl rfl) (by
      rw [← List.flatMap_def]; exact List.flatMap_singleton' _)
    simpa [hi] using this
  · intro e he
    rcases e with a | j
    · have h5 : a ∈ (bt S w i).flatMap (symW S) := List.mem_flatMap.2 ⟨_, he, by simp [symW]⟩
      rw [h1] at h5
      have := esz_mem (List.mem_of_mem_take h5)
      rw [esz_nat] at this; rw [esz_inl]; omega
    · have := h2 j he
      have := esz_pos w
      rw [esz_inr]; omega

theorem best_size (S : St) (w : List ℕ) : esz (best S w) ≤ esz w * (esz w + 2 * S.length + 4) + 1 := by
  obtain ⟨h1, h2⟩ := bt_size S w (le_refl w.length)
  rw [best_eq]
  refine (esz_syms h2).trans ?_
  have := esz_length w
  have : (bt S w w.length).length ≤ esz w := by omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) 1

@[fun_prop] theorem PT.best {S : α → St} {w : α → List ℕ} (hS : PT S) (hw : PT w) : PT fun a => Grammar.best (S a) (w a) := by
  unfold Grammar.best
  refine PT.getD ?_ hw.length (PT.const _)
  unfold Grammar.btab
  refine PT.foldl' (g := fun a i t => t ++ [Grammar.ent (S a) (w a) t i]) hw.length.range (PT.const _) (by fun_prop)
    (fun a => ((w a).length + 1) * ((w a).length * ((2 * (w a).sum + 2 * (w a).length + 1) + 2 * (S a).length + 3 + 1) + 2) + 1)
    (by fun_prop) fun a p hp => ?_
  have hp' : p = List.range p.length := by
    have := List.prefix_iff_eq_take.1 hp
    rw [List.take_range] at this
    have h2 := hp.length_le
    rw [List.length_range] at h2
    rwa [min_eq_left h2] at this
  have hl : p.length ≤ (w a).length := by simpa using hp.length_le
  rw [hp']
  generalize p.length = k at hl
  show esz (Grammar.btab (S a) (w a) k) ≤ _
  rw [← esz_nats]
  have key : ∀ k ≤ (w a).length, esz (Grammar.btab (S a) (w a) k) ≤
      (k + 1) * ((w a).length * (esz (w a) + 2 * (S a).length + 3 + 1) + 2) + 1 := by
    intro k
    induction k with
    | zero => intro _; simp [Grammar.btab]
    | succ k ih =>
      intro hk
      rw [btab_succ]
      have h1 := esz_append (Grammar.btab (S a) (w a) k) [Grammar.ent (S a) (w a) (Grammar.btab (S a) (w a) k) k]
      have h2 : Grammar.ent (S a) (w a) (Grammar.btab (S a) (w a) k) k = bt (S a) (w a) (k + 1) := by
        unfold bt; rw [btab_succ, List.getD_append_right _ _ _ _ (by rw [btab_length]), btab_length]; simp
      obtain ⟨b1, b2⟩ := bt_size (S a) (w a) hk
      have h3 := esz_syms b2
      have h4 := Nat.mul_le_mul_right (esz (w a) + 2 * (S a).length + 3 + 1) (b1.trans hk)
      rw [h2] at h1 ⊢
      simp only [esz_cons, esz_nil] at h1
      have := ih (by omega)
      rw [Nat.succ_mul (k + 1)]
      omega
  exact (key k hl).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)

@[fun_prop] theorem PT.wr {S : α → St} {w : α → List ℕ} (hS : PT S) (hw : PT w) : PT fun a => Grammar.wr (S a) (w a) :=
  (show PT fun a => _root_.cond (Grammar.isAv (S a) (w a)) (S a) (S a ++ [(w a, Grammar.best (S a) (w a))]) by fun_prop).congr fun a => by
    unfold Grammar.wr; simp only [Bool.cond_eq_ite]

theorem wr_size (S : St) (w : List ℕ) : (wr S w).length ≤ S.length + 1 ∧
    esz (wr S w) ≤ esz S + (esz w * (esz w + 2 * S.length + 4) + esz w + 5) := by
  unfold wr
  split_ifs
  · exact ⟨by omega, by omega⟩
  · refine ⟨by simp, ?_⟩
    have h1 := esz_append S [(w, best S w)]
    simp only [esz_cons, esz_nil, esz_pair] at h1
    have := best_size S w
    omega

/-- a bound for many writes -/
def wbd (W N : ℕ) : ℕ := W * (W + 2 * N + 4) + W + 5

theorem wbd_mono {W W' N N' : ℕ} (h : W ≤ W') (h' : N ≤ N') : wbd W N ≤ wbd W' N' := by
  unfold wbd
  have := Nat.mul_le_mul h (show W + 2 * N + 4 ≤ W' + 2 * N' + 4 by omega)
  omega

theorem wrs_size (ps : List (List ℕ)) : ∀ (S : St) (W N : ℕ), (∀ p ∈ ps, esz p ≤ W) → S.length + ps.length ≤ N →
    (ps.foldl wr S).length ≤ S.length + ps.length ∧ esz (ps.foldl wr S) ≤ esz S + ps.length * wbd W N := by
  induction ps with
  | nil => intro S W N _ _; simp
  | cons p ps ih =>
    intro S W N h h'
    obtain ⟨a1, a2⟩ := wr_size S p
    rw [List.length_cons] at h' ⊢
    obtain ⟨b1, b2⟩ := ih (wr S p) W N (fun q hq => h q (List.mem_cons_of_mem _ hq)) (by omega)
    have h3 : esz p * (esz p + 2 * S.length + 4) + esz p + 5 ≤ wbd W N := wbd_mono (h p (by simp)) (by omega)
    rw [List.foldl_cons, Nat.succ_mul]
    exact ⟨by omega, by omega⟩

@[fun_prop] theorem PT.wbd {W N : α → ℕ} (hW : PT W) (hN : PT N) : PT fun a => Grammar.wbd (W a) (N a) := by
  unfold Grammar.wbd; fun_prop

/-- the size of the code, computed -/
theorem PT.pbn {f : α → ℕ} {g : α → ℕ} (hg : PT g) (h : ∀ a, f a ≤ g a) : PB f :=
  hg.pb.mono fun a => (h a).trans (by rw [esz_nat]; omega)

theorem PB.wbd {W N : α → ℕ} (hW : PB W) (hN : PB N) : PB fun a => wbd (W a) (N a) := by
  unfold Grammar.wbd
  exact ((hW.mul ((hW.add ((PB.const 2).mul hN)).add (PB.const 4))).add hW).add (PB.const 5)

theorem PT.foldlPB {β σ : Type} [Enc β] [Enc σ] {l : α → List β} {i : α → σ} {g : α → β → σ → σ} (hl : PT l) (hi : PT i)
    (hg : PT fun x : α × β × σ => g x.1 x.2.1 x.2.2) (b : α → ℕ) (hb : PB b)
    (B : ∀ a p, p <+: l a → esz (p.foldl (fun s x => g a x s) (i a)) ≤ b a) :
    PT fun a => (l a).foldl (fun s x => g a x s) (i a) := PT.foldl hl hi hg ⟨b, hb, B⟩

@[fun_prop] theorem PT.wrs {S : α → St} {ps : α → List (List ℕ)} (hS : PT S) (hp : PT ps) :
    PT fun a => (ps a).foldl Grammar.wr (S a) := by
  refine PT.foldlPB (g := fun _ p S => Grammar.wr S p) hp hS (by fun_prop)
    (fun a => esz (S a) + esz (ps a) * Grammar.wbd (esz (ps a)) (esz (S a) + esz (ps a)))
    (hS.pb.add (hp.pb.mul (hp.pb.wbd (hS.pb.add hp.pb)))) fun a p hpre => ?_
  have h1 := esz_length (ps a)
  have h2 := esz_length (S a)
  have h3 := hpre.length_le
  obtain ⟨-, h4⟩ := wrs_size p (S a) (esz (ps a)) (esz (S a) + esz (ps a))
    (fun q hq => by have := esz_mem (hpre.subset hq); omega) (by omega)
  exact h4.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

@[fun_prop] theorem PT.cmd (C0 : ℕ) {S : α → St} {c : α → List ℕ × List (List ℕ)} (hS : PT S) (hc : PT c) :
    PT fun a => Grammar.cmd C0 (S a) (c a) :=
  (show PT fun a => Grammar.wr (_root_.cond (decide ((Grammar.best (S a) (c a).1).length ≤ C0)) (S a) ((c a).2.foldl Grammar.wr (S a))) (c a).1
    by fun_prop).congr fun a => by
    unfold Grammar.cmd
    by_cases h : (Grammar.best (S a) (c a).1).length ≤ C0 <;> simp [h]

theorem cmd_size (C0 : ℕ) (S : St) (c : List ℕ × List (List ℕ)) {W N : ℕ} (hW : esz c ≤ W) (hN : S.length + esz c ≤ N) :
    (cmd C0 S c).length ≤ S.length + esz c ∧ esz (cmd C0 S c) ≤ esz S + esz c * wbd W N := by
  obtain ⟨w, ps⟩ := c
  rw [esz_pair] at hW hN
  have h1 := esz_length ps
  have h2 := esz_pos w
  obtain ⟨a1, a2⟩ := wrs_size ps S W N (fun p hp => by have := esz_mem hp; omega) (by omega)
  have key : ∀ S' : St, S'.length ≤ S.length + ps.length → esz S' ≤ esz S + ps.length * wbd W N →
      (wr S' w).length ≤ S.length + esz (w, ps) ∧ esz (wr S' w) ≤ esz S + esz (w, ps) * wbd W N := by
    intro S' g1 g2
    obtain ⟨b1, b2⟩ := wr_size S' w
    have b3 : esz w * (esz w + 2 * S'.length + 4) + esz w + 5 ≤ wbd W N := wbd_mono (by omega) (by omega)
    have b4 : (ps.length + 1) * wbd W N ≤ esz (w, ps) * wbd W N := Nat.mul_le_mul_right _ (by rw [esz_pair]; omega)
    rw [Nat.succ_mul] at b4
    exact ⟨by rw [esz_pair]; omega, by omega⟩
  unfold cmd
  split_ifs
  · exact key S (by omega) (by omega)
  · exact key _ a1 a2

theorem run_size (C0 : ℕ) (L : List (List ℕ × List (List ℕ))) : ∀ (S : St) (W N : ℕ), (∀ c ∈ L, esz c ≤ W) →
    S.length + esz L ≤ N → esz (run C0 L S) ≤ esz S + esz L * wbd W N := by
  induction L with
  | nil => intro S W N _ _; show esz S ≤ _; omega
  | cons c L ih =>
    intro S W N h h'
    rw [esz_cons] at h' ⊢
    obtain ⟨a1, a2⟩ := cmd_size C0 S c (h c (by simp)) (show S.length + esz c ≤ N by omega)
    have := ih (cmd C0 S c) W N (fun d hd => h d (List.mem_cons_of_mem _ hd)) (by omega)
    show esz (run C0 L (cmd C0 S c)) ≤ _
    rw [Nat.add_mul, Nat.add_mul]; omega

@[fun_prop] theorem PT.runs (C0 : ℕ) {S : α → St} {L : α → List (List ℕ × List (List ℕ))} (hS : PT S) (hL : PT L) :
    PT fun a => Grammar.run C0 (L a) (S a) := by
  unfold Grammar.run
  refine PT.foldlPB (g := fun _ c S => Grammar.cmd C0 S c) hL hS (by fun_prop)
    (fun a => esz (S a) + esz (L a) * Grammar.wbd (esz (L a)) (esz (S a) + esz (L a)))
    (hS.pb.add (hL.pb.mul (hL.pb.wbd (hS.pb.add hL.pb)))) fun a p hpre => ?_
  have h2 := esz_length (S a)
  have h3 := esz_sublist hpre.sublist
  exact (run_size C0 p (S a) (esz (L a)) (esz (S a) + esz (L a))
    (fun q hq => by have := esz_mem (hpre.subset hq); omega) (by omega)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) _)

end

end Grammar
