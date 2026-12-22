import Grammar.Poly

/-! # A small library of polynomial-time functions -/

namespace Grammar
open Enc

variable {α β γ σ : Type} [Enc α] [Enc β] [Enc γ] [Enc σ]

namespace PT

/-- a fold whose accumulator grows by a bounded amount per step -/
theorem foldl_add {l : α → List β} {i : α → σ} {g : α → β → σ → σ} (hl : PT l) (hi : PT i)
    (hg : PT fun x : α × β × σ => g x.1 x.2.1 x.2.2)
    (B : ∃ b : α → ℕ, PB b ∧ ∀ a, ∀ x ∈ l a, ∀ s, esz (g a x s) ≤ esz s + b a) :
    PT fun a => (l a).foldl (fun s x => g a x s) (i a) := by
  obtain ⟨b, hb, h⟩ := B
  refine foldl hl hi hg ⟨fun a => esz (i a) + esz (l a) * b a, hi.pb.add (hl.pb.mul hb), fun a p hp => ?_⟩
  have key : ∀ p : List β, (∀ x ∈ p, x ∈ l a) → ∀ s, esz (p.foldl (fun s x => g a x s) s) ≤ esz s + p.length * b a := by
    intro p
    induction p with
    | nil => intro _ s; simp
    | cons x p ih =>
      intro h1 s
      have := ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) (g a x s)
      have := h a x (h1 x (by simp)) s
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]; omega
  refine (key p (fun x hx => hp.subset hx) _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  have := esz_length (l a); have := hp.length_le; omega

theorem headD {f : α → List β} {g : α → β} (hf : PT f) (hg : PT g) : PT fun a => (f a).headD (g a) := by
  have h : PT fun a => (f a).foldl (fun (s : Bool × β) x => if s.1 then s else (true, x)) (false, g a) :=
    foldl_add (g := fun _ x s => if s.1 then s else (true, x)) hf ((const false).pair hg)
      (ite id.snd.snd.fst id.snd.snd ((const true).pair id.snd.fst))
      ⟨fun a => esz (f a) + 10, hf.pb.add (PB.const _), fun a x hx s => by
        have := esz_mem hx; have := esz_bool true
        split_ifs <;> simp; omega⟩
  refine h.snd.congr fun a => ?_
  cases h' : f a with
  | nil => simp
  | cons x l =>
    have : ∀ l : List β, l.foldl (fun (s : Bool × β) x => if s.1 then s else (true, x)) (true, x) = (true, x) := by
      intro l; induction l with
      | nil => rfl
      | cons y l ih => simpa using ih
    simp [this]

theorem not {f : α → Bool} (hf : PT f) : PT fun a => !f a :=
  (ite hf (const false) (const true)).congr fun a => by cases f a <;> rfl
theorem and {f g : α → Bool} (hf : PT f) (hg : PT g) : PT fun a => f a && g a :=
  (ite hf hg (const false)).congr fun a => by cases f a <;> rfl
theorem or {f g : α → Bool} (hf : PT f) (hg : PT g) : PT fun a => f a || g a :=
  (ite hf (const true) hg).congr fun a => by cases f a <;> rfl

theorem reverse {f : α → List β} (hf : PT f) : PT fun a => (f a).reverse := by
  refine (foldl_add (g := fun _ x (s : List β) => x :: s) hf (const []) (id.snd.fst.cons id.snd.snd)
    ⟨fun a => esz (f a), hf.pb, fun a x hx s => ?_⟩).congr fun a => ?_
  · have := esz_mem hx; simp; omega
  · have : ∀ l s : List β, l.foldl (fun s x => x :: s) s = l.reverse ++ s := by
      intro l; induction l with
      | nil => simp
      | cons x l ih => intro s; simp [ih]
    simp

theorem append {f g : α → List β} (hf : PT f) (hg : PT g) : PT fun a => f a ++ g a := by
  refine (foldl_add (g := fun _ x (s : List β) => x :: s) hf.reverse hg (id.snd.fst.cons id.snd.snd)
    ⟨fun a => esz (f a), hf.pb, fun a x hx s => ?_⟩).congr fun a => ?_
  · have := esz_mem (List.mem_reverse.1 hx); simp; omega
  · have : ∀ l s : List β, l.foldl (fun s x => x :: s) s = l.reverse ++ s := by
      intro l; induction l with
      | nil => simp
      | cons x l ih => intro s; simp [ih]
    rw [this, List.reverse_reverse]

/-- the general list builder -/
theorem flatMap {f : α → List β} {g : α → β → List γ} (hf : PT f) (hg : PT fun x : α × β => g x.1 x.2) :
    PT fun a => (f a).flatMap (g a) := by
  obtain ⟨k, hk⟩ := hg.pb
  refine (foldl_add (g := fun a x (s : List γ) => s ++ g a x) hf (const [])
    (id.snd.snd.append (hg.comp (id.fst.pair id.snd.fst)))
    ⟨fun a => k * ((esz a + esz (f a) + 1) + 1) ^ k, ?_, fun a x hx s => ?_⟩).congr fun a => ?_
  · exact (PB.const k).mul ((((PB.self.add hf.pb).add (PB.const 1)).add (PB.const 1)).pow k)
  · have h1 := hk (a, x)
    have h2 := esz_mem hx
    have h3 := esz_append s (g a x)
    have h4 : k * (esz (a, x) + 1) ^ k ≤ k * ((esz a + esz (f a) + 1) + 1) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp; omega) _)
    simp only at h1
    show esz (s ++ g a x) ≤ esz s + k * ((esz a + esz (f a) + 1) + 1) ^ k
    omega
  · have : ∀ (l : List β) (s : List γ), l.foldl (fun s x => s ++ g a x) s = s ++ l.flatMap (g a) := by
      intro l; induction l with
      | nil => simp
      | cons x l ih => intro s; simp [ih]
    rw [this]; simp

theorem map {f : α → List β} {g : α → β → γ} (hf : PT f) (hg : PT fun x : α × β => g x.1 x.2) :
    PT fun a => (f a).map (g a) :=
  (flatMap (g := fun a x => [g a x]) hf (hg.cons (const []))).congr fun a => by
    induction f a with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, ih]; rfl

theorem filter {f : α → List β} {g : α → β → Bool} (hf : PT f) (hg : PT fun x : α × β => g x.1 x.2) :
    PT fun a => (f a).filter (g a) :=
  (flatMap (g := fun a x => if g a x then [x] else []) hf
    (ite hg (id.snd.cons (const [])) (const []))).congr fun a => by
    induction f a with
    | nil => rfl
    | cons x l ih => simp only [List.flatMap_cons, List.filter_cons, ih]; split_ifs <;> simp

theorem all {f : α → List β} {g : α → β → Bool} (hf : PT f) (hg : PT fun x : α × β => g x.1 x.2) :
    PT fun a => (f a).all (g a) :=
  ((hf.filter (g := fun a x => !g a x) hg.not).isEmpty).congr fun a => by
    induction f a with
    | nil => rfl
    | cons x l ih =>
      simp only [List.filter_cons, List.all_cons, ← ih]; cases g a x <;> simp

theorem any {f : α → List β} {g : α → β → Bool} (hf : PT f) (hg : PT fun x : α × β => g x.1 x.2) :
    PT fun a => (f a).any (g a) :=
  (hf.all (g := fun a x => !g a x) hg.not).not.congr fun a => by
    induction f a with
    | nil => rfl
    | cons x l ih => simp only [List.all_cons, List.any_cons, ← ih]; cases g a x <;> simp

/-! ## Numbers -/

/-- change the type without changing the code -/
theorem cast {δ : Type} [Enc δ] {f : α → β} (g : α → δ) (hf : PT f) (h : ∀ a, enc (g a) = enc (f a)) : PT g := by
  obtain ⟨⟨k, hk⟩, hb⟩ := hf
  refine ⟨⟨k, fun m => ?_⟩, hb.mono fun a => by unfold esz; rw [h]⟩
  obtain ⟨c, hc⟩ := hk m
  exact ⟨c, fun s a ha => by rw [h]; exact hc s a ha⟩

theorem enc_replicate (n : ℕ) : enc (List.replicate n ()) = enc n := by
  show encList _ = encList _
  simp [enc]

theorem units {f : α → ℕ} (hf : PT f) : PT fun a => List.replicate (f a) () :=
  cast _ hf fun a => enc_replicate _
theorem length {f : α → List β} (hf : PT f) : PT fun a => (f a).length :=
  cast _ (hf.map (g := fun _ _ => ()) (const ())) fun a => by
    rw [← enc_replicate]; congr 1; simp [List.map_const']
theorem succ {f : α → ℕ} (hf : PT f) : PT fun a => f a + 1 :=
  ((const ()).cons hf.units).length.congr fun a => by simp
theorem pred {f : α → ℕ} (hf : PT f) : PT fun a => f a - 1 :=
  hf.units.tail.length.congr fun a => by simp
theorem add {f g : α → ℕ} (hf : PT f) (hg : PT g) : PT fun a => f a + g a :=
  (hf.units.append hg.units).length.congr fun a => by simp
theorem mul {f g : α → ℕ} (hf : PT f) (hg : PT g) : PT fun a => f a * g a :=
  (flatMap (g := fun a _ => List.replicate (g a) ()) hf.units (hg.comp id.fst).units).length.congr fun a => by
    simp
theorem sub {f g : α → ℕ} (hf : PT f) (hg : PT g) : PT fun a => f a - g a := by
  refine (foldl_add (g := fun _ (_ : Unit) s => s - 1) hg.units hf id.snd.snd.pred
    ⟨fun _ => 0, PB.const 0, fun a x _ s => by simp⟩).congr fun a => ?_
  have : ∀ n s : ℕ, (List.replicate n ()).foldl (fun s _ => s - 1) s = s - n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro s; simp only [List.replicate_succ, List.foldl_cons, ih]; omega
  exact this _ _
theorem le {f g : α → ℕ} (hf : PT f) (hg : PT g) : PT fun a => decide (f a ≤ g a) :=
  (hf.sub hg).units.isEmpty.congr fun a => by
    rcases h : f a - g a with _ | n
    · simp; omega
    · simp [List.replicate_succ]; omega
theorem lt {f g : α → ℕ} (hf : PT f) (hg : PT g) : PT fun a => decide (f a < g a) :=
  hf.succ.le hg
theorem range {f : α → ℕ} (hf : PT f) : PT fun a => List.range (f a) := by
  have key : ∀ l : List Unit, l.foldl (fun (s : List ℕ) _ => s ++ [s.length]) [] = List.range l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l x ih => rw [List.foldl_append, ih]; simp [List.range_succ]
  refine (foldl (g := fun _ (_ : Unit) (s : List ℕ) => s ++ [s.length]) hf.units (const [])
    (id.snd.snd.append (id.snd.snd.length.cons (const [])))
    ⟨fun a => esz (f a) * (2 * esz (f a)) + 1, (hf.pb.mul ((PB.const 2).mul hf.pb)).add (PB.const 1),
      fun a p hp => ?_⟩).congr fun a => ?_
  · rw [key, esz_list]
    have h1 := hp.length_le
    rw [List.length_replicate] at h1
    have h2 : ((List.range p.length).map fun a => esz a + 1).sum ≤ p.length * (2 * p.length) := by
      have := List.sum_le_card_nsmul ((List.range p.length).map fun a => esz a + 1) (2 * p.length) (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := List.mem_range.1 hy; simp; omega)
      simpa using this
    have h3 : p.length ≤ esz (f a) := by simp; omega
    exact Nat.succ_le_succ (h2.trans (Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ h3)))
  · rw [key]; simp
theorem sum {f : α → List ℕ} (hf : PT f) : PT fun a => (f a).sum :=
  (flatMap (g := fun _ x => List.replicate x ()) hf id.snd.units).length.congr fun a => by
    simp [List.length_flatMap]

/-! ## Equality -/

/-- equality can be tested in polynomial time -/
class PEq (β : Type) [Enc β] [DecidableEq β] : Prop where
  eq : PT fun x : β × β => decide (x.1 = x.2)

theorem eq [DecidableEq β] [PEq β] {f g : α → β} (hf : PT f) (hg : PT g) : PT fun a => decide (f a = g a) :=
  PEq.eq.comp (hf.pair hg)

instance : PEq ℕ := ⟨((id.fst.le id.snd).and (id.snd.le id.fst)).congr fun a => by
  rw [← Bool.decide_and]; congr 1; exact propext ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩⟩
instance : PEq Bool := ⟨(ite id.fst id.snd id.snd.not).congr fun a => by
  obtain ⟨a, b⟩ := a; cases a <;> cases b <;> rfl⟩
instance [DecidableEq β] [DecidableEq γ] [PEq β] [PEq γ] : PEq (β × γ) :=
  ⟨((eq id.fst.fst id.snd.fst).and (eq id.fst.snd id.snd.snd)).congr fun a => by
    rw [← Bool.decide_and]; congr 1; exact propext Prod.ext_iff.symm⟩
instance [DecidableEq β] [PEq β] : PEq (List β) := by
  refine ⟨?_⟩
  -- state: still equal, rest of the second list
  have h : PT fun x : List β × List β => x.1.foldl
      (fun (s : Bool × List β) b => (s.1 && decide (s.2.head? = some b), s.2.tail)) (true, x.2) := by
    refine foldl_add (g := fun _ b (s : Bool × List β) => (s.1 && decide (s.2.head? = some b), s.2.tail))
      id.fst ((const true).pair id.snd) ?_ ⟨fun _ => 3, PB.const 3, fun a x _ s => ?_⟩
    · refine (id.snd.snd.fst.and ?_).pair id.snd.snd.snd.tail
      refine (id.snd.snd.snd.isEmpty.not.and (eq (id.snd.snd.snd.headD id.snd.fst) id.snd.fst)).congr fun a => ?_
      obtain ⟨_, b, _, l⟩ := a
      cases l <;> simp
    · have h1 := esz_bool (s.1 && decide (s.2.head? = some x))
      have h2 := esz_sublist (List.tail_sublist s.2)
      have := esz_pos s.1
      obtain ⟨u, v⟩ := s
      simp only [esz_pair] at *; omega
  refine (h.fst.and h.snd.isEmpty).congr fun x => ?_
  obtain ⟨l, l'⟩ := x
  have key : ∀ (l l' : List β) (c : Bool), (((l.foldl (fun (s : Bool × List β) b =>
      (s.1 && decide (s.2.head? = some b), s.2.tail)) (c, l')).1) && ((l.foldl (fun (s : Bool × List β) b =>
      (s.1 && decide (s.2.head? = some b), s.2.tail)) (c, l')).2).isEmpty) = (c && decide (l = l')) := by
    intro l; induction l with
    | nil => intro l' c; cases l' <;> simp
    | cons a l ih =>
      intro l' c
      rw [List.foldl_cons, ih]
      cases l' with
      | nil => simp
      | cons b l' =>
        cases c <;> simp
        by_cases h : b = a
        · subst h; simp only [Option.some.injEq, List.cons.injEq, true_and, decide_true]; exact decide_eq_decide.2 Iff.rfl
        · simp [h, Ne.symm h]
  simpa using key l l' true

end PT

end Grammar
