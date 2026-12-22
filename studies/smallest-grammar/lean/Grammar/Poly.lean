import Grammar.Statement

/-! # Functions computed by WHILE programs in polynomial time

`PT f` says: one program maps the code of `a` to the code of `f a` in polynomial time, and the code of
`f a` has polynomial size. The program works in the variables from `m` on, for every `m`. -/

namespace Grammar

/-- number of nodes -/
def Tree.sz : Tree → ℕ
  | .nil => 1
  | .node l r => l.sz + r.sz + 1

theorem Tree.sz_pos (t : Tree) : 1 ≤ t.sz := by cases t <;> simp [Tree.sz]

/-- polynomial bounds are closed under composition -/
theorem poly_comp (k l : ℕ) : ∃ p : ℕ, ∀ a b : ℕ, 1 ≤ a → b ≤ k * (a + 1) ^ k →
    l * (b + 1) ^ l ≤ p * (a + 1) ^ p := by
  refine ⟨l * (k + 1) ^ l + k * l, fun a b ha hb => ?_⟩
  have h1 : b + 1 ≤ (k + 1) * (a + 1) ^ k := by
    have : 1 ≤ (a + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc l * (b + 1) ^ l ≤ l * ((k + 1) * (a + 1) ^ k) ^ l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = l * (k + 1) ^ l * (a + 1) ^ (k * l) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (l * (k + 1) ^ l + k * l) * (a + 1) ^ (l * (k + 1) ^ l + k * l) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

theorem poly_mono {k p a : ℕ} (h : k ≤ p) : k * (a + 1) ^ k ≤ p * (a + 1) ^ p :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right (by omega) h)

theorem poly_add (k l : ℕ) : ∃ p : ℕ, ∀ a : ℕ, k * (a + 1) ^ k + l * (a + 1) ^ l ≤ p * (a + 1) ^ p := by
  refine ⟨k + l, fun a => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem poly_mul (k l : ℕ) : ∃ p : ℕ, ∀ a : ℕ, (k * (a + 1) ^ k) * (l * (a + 1) ^ l) ≤ p * (a + 1) ^ p := by
  refine ⟨k * l + (k + l), fun a => ?_⟩
  calc _ = (k * l) * (a + 1) ^ (k + l) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

class Enc (α : Type) where
  enc : α → Tree

open Enc

instance : Enc Tree := ⟨fun t => t⟩
instance : Enc Unit := ⟨fun _ => .nil⟩
instance : Enc ℕ := ⟨encNat⟩
instance : Enc Bool := ⟨fun b => if b then .node .nil .nil else .nil⟩
instance {α β : Type} [Enc α] [Enc β] : Enc (α × β) := ⟨fun p => .node (enc p.1) (enc p.2)⟩
instance {α : Type} [Enc α] : Enc (List α) := ⟨fun l => encList (l.map enc)⟩

/-- size of the code -/
def esz {α : Type} [Enc α] (a : α) : ℕ := (enc a).sz

theorem esz_pos {α : Type} [Enc α] (a : α) : 1 ≤ esz a := Tree.sz_pos _

@[simp] theorem esz_pair {α β : Type} [Enc α] [Enc β] (a : α) (b : β) : esz (a, b) = esz a + esz b + 1 := rfl
@[simp] theorem esz_nil {α : Type} [Enc α] : esz ([] : List α) = 1 := rfl
@[simp] theorem esz_cons {α : Type} [Enc α] (a : α) (l : List α) : esz (a :: l) = esz a + esz l + 1 := rfl
@[simp] theorem esz_nat (n : ℕ) : esz n = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : esz (n + 1) = 1 + esz n + 1 := by
      show (encNat (n + 1)).sz = 1 + (encNat n).sz + 1
      simp [encNat, List.replicate_succ, encList, Tree.sz]
    omega
theorem esz_bool (b : Bool) : esz b ≤ 3 := by cases b <;> simp [esz, enc, Tree.sz]

theorem esz_list {α : Type} [Enc α] (l : List α) : esz l = (l.map fun a => esz a + 1).sum + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [esz_cons, ih]; simp; omega

theorem esz_append {α : Type} [Enc α] (l l' : List α) : esz (l ++ l') + 1 = esz l + esz l' := by
  simp [esz_list]; omega

theorem esz_mem {α : Type} [Enc α] {l : List α} {a : α} (h : a ∈ l) : esz a + 2 ≤ esz l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    have := esz_pos l
    have := esz_pos b
    rcases List.mem_cons.1 h with rfl | h
    · simp; omega
    · have := ih h; simp; omega

theorem esz_length {α : Type} [Enc α] (l : List α) : 2 * l.length + 1 ≤ esz l := by
  induction l with
  | nil => simp
  | cons a l ih => have := esz_pos a; simp; omega

theorem esz_sublist {α : Type} [Enc α] {l l' : List α} (h : l.Sublist l') : esz l ≤ esz l' := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => simp; omega
  | cons_cons a _ ih => simp; omega

/-- polynomially bounded -/
def PB {α : Type} [Enc α] (f : α → ℕ) : Prop := ∃ k, ∀ a, f a ≤ k * (esz a + 1) ^ k

/-- computable in polynomial time -/
structure PT {α β : Type} [Enc α] [Enc β] (f : α → β) : Prop where
  run : ∃ k : ℕ, ∀ m : ℕ, ∃ c : Cmd, ∀ (s : Store) (a : α), s m = enc a → ∃ s' t, Runs c s s' t ∧
    s' m = enc (f a) ∧ (∀ i < m, s' i = s i) ∧ t ≤ k * (esz a + 1) ^ k
  pb : PB fun a => esz (f a)

section
variable {α β γ σ : Type} [Enc α] [Enc β] [Enc γ] [Enc σ]

theorem PB.mono {f g : α → ℕ} (hg : PB g) (h : ∀ a, f a ≤ g a) : PB f := by
  obtain ⟨k, hk⟩ := hg; exact ⟨k, fun a => (h a).trans (hk a)⟩
theorem PB.add {f g : α → ℕ} (hf : PB f) (hg : PB g) : PB fun a => f a + g a := by
  obtain ⟨k, hk⟩ := hf; obtain ⟨l, hl⟩ := hg; obtain ⟨p, hp⟩ := poly_add k l
  exact ⟨p, fun a => (Nat.add_le_add (hk a) (hl a)).trans (hp _)⟩
theorem PB.mul {f g : α → ℕ} (hf : PB f) (hg : PB g) : PB fun a => f a * g a := by
  obtain ⟨k, hk⟩ := hf; obtain ⟨l, hl⟩ := hg; obtain ⟨p, hp⟩ := poly_mul k l
  exact ⟨p, fun a => (Nat.mul_le_mul (hk a) (hl a)).trans (hp _)⟩
theorem PB.const (c : ℕ) : PB fun _ : α => c :=
  ⟨c, fun _ => Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)⟩
theorem PB.self : PB fun a : α => esz a := ⟨1, fun a => by simp⟩
theorem PB.pow {f : α → ℕ} (hf : PB f) (n : ℕ) : PB fun a => f a ^ n := by
  induction n with
  | zero => simpa using PB.const (α := α) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf


theorem big {S : ℕ} (hS : 1 ≤ S) : 1000 ≤ 20 * (S + 1) ^ 20 := by
  have : 2 ^ 20 ≤ (S + 1) ^ 20 := Nat.pow_le_pow_left (by omega) _
  omega

namespace PT

theorem congr {f g : α → β} (hf : PT f) (h : ∀ a, f a = g a) : PT g := by
  rwa [show g = f from funext fun a => (h a).symm]

/-- an expression in one variable -/
theorem expr (e : ℕ → Expr) (f : α → β) (K : ℕ) (h : ∀ m s a, s m = enc a → (e m).eval s = enc (f a))
    (hc : ∀ m, (e m).cost ≤ K) (hs : PB fun a => esz (f a)) : PT f := by
  refine ⟨⟨K + 1, fun m => ⟨.assign m (e m), fun s a ha => ⟨_, _, Runs.assign m (e m) s, by simp [h m s a ha],
    fun i hi => by simp [Function.update, Nat.ne_of_lt hi], ?_⟩⟩⟩, hs⟩
  have : 1 ≤ (esz a + 1) ^ (K + 1) := Nat.one_le_pow _ _ (by omega)
  have := hc m
  nlinarith

theorem id : PT fun a : α => a := expr (fun m => .var m) _ 1 (fun _ _ _ h => h) (fun _ => le_rfl) PB.self

def lit : Tree → Expr
  | .nil => .nil
  | .node l r => .cons (lit l) (lit r)
theorem lit_eval (t : Tree) (s : Store) : (lit t).eval s = t := by
  induction t with
  | nil => rfl
  | node l r hl hr => simp [lit, Expr.eval, hl, hr]

theorem const (b : β) : PT fun _ : α => b :=
  expr (fun _ => lit (enc b)) _ (lit (enc b)).cost (fun _ s _ _ => lit_eval _ s) (fun _ => le_rfl) (PB.const _)

theorem comp {f : β → γ} {g : α → β} (hf : PT f) (hg : PT g) : PT fun a => f (g a) := by
  obtain ⟨⟨k, hk⟩, ⟨a, ha⟩⟩ := hf
  obtain ⟨⟨l, hl⟩, ⟨b, hb⟩⟩ := hg
  obtain ⟨p, hp⟩ := poly_comp b k
  obtain ⟨q, hq⟩ := poly_add l p
  obtain ⟨p', hp'⟩ := poly_comp b a
  refine ⟨⟨q, fun m => ?_⟩, ⟨p', fun x => (ha _).trans (hp' _ _ (esz_pos x) (hb x))⟩⟩
  obtain ⟨c, hc⟩ := hk m
  obtain ⟨d, hd⟩ := hl m
  refine ⟨.seq d c, fun s x hx => ?_⟩
  obtain ⟨s1, t1, r1, v1, f1, b1⟩ := hd s x hx
  obtain ⟨s2, t2, r2, v2, f2, b2⟩ := hc s1 _ v1
  exact ⟨s2, _, r1.seq r2, v2, fun i hi => (f2 i hi).trans (f1 i hi),
    (Nat.add_le_add b1 (b2.trans (hp _ _ (esz_pos x) (hb _)))).trans (hq _)⟩

theorem pair {f : α → β} {g : α → γ} (hf : PT f) (hg : PT g) : PT fun a => (f a, g a) := by
  obtain ⟨⟨k, hk⟩, ha⟩ := hf
  obtain ⟨⟨l, hl⟩, hb⟩ := hg
  obtain ⟨p, hp⟩ := poly_add k l
  obtain ⟨p1, hp1⟩ := poly_add p 20
  refine ⟨⟨p1, fun m => ?_⟩, ((ha.add hb).add (PB.const 1)).mono fun a => by simp⟩
  obtain ⟨c, hc⟩ := hk (m + 1)
  obtain ⟨d, hd⟩ := hl (m + 2)
  refine ⟨.seq (.assign (m + 1) (.var m)) (.seq c (.seq (.assign (m + 2) (.var m)) (.seq d
    (.assign m (.cons (.var (m + 1)) (.var (m + 2))))))), fun s x hx => ?_⟩
  obtain ⟨s1, t1, r1, v1, f1, b1⟩ := hc (Function.update s (m + 1) (s m)) x (by simp [hx])
  have e1 : s1 m = enc x := by rw [f1 m (by omega)]; simp [Function.update, hx]
  obtain ⟨s2, t2, r2, v2, f2, b2⟩ := hd (Function.update s1 (m + 2) (s1 m)) x (by simp [e1])
  refine ⟨_, _, (Runs.assign _ _ s).seq (r1.seq ((Runs.assign _ _ s1).seq (r2.seq (Runs.assign _ _ s2)))), ?_, ?_, ?_⟩
  · have : s2 (m + 1) = enc (f x) := by
      rw [f2 _ (by omega), Function.update_of_ne (by omega), v1]
    simp only [Function.update_self, Expr.eval, this, v2]; rfl
  · intro i hi
    rw [Function.update_of_ne (by omega), f2 i (by omega), Function.update_of_ne (by omega), f1 i (by omega),
      Function.update_of_ne (by omega)]
  · have h1 := hp (esz x)
    have h2 := hp1 (esz x)
    have h3 := big (esz_pos x)
    simp only [Expr.cost]
    omega

theorem fst {f : α → β × γ} (hf : PT f) : PT fun a => (f a).1 :=
  comp (f := fun p : β × γ => p.1) (expr (fun m => .hd (.var m)) _ 2
    (fun m s a h => by simp [Expr.eval, h, enc]) (fun _ => le_rfl) (PB.self.mono fun a => by
      obtain ⟨a, b⟩ := a; simp; omega)) hf
theorem snd {f : α → β × γ} (hf : PT f) : PT fun a => (f a).2 :=
  comp (f := fun p : β × γ => p.2) (expr (fun m => .tl (.var m)) _ 2
    (fun m s a h => by simp [Expr.eval, h, enc]) (fun _ => le_rfl) (PB.self.mono fun a => by
      obtain ⟨a, b⟩ := a; simp; omega)) hf
theorem cons {f : α → β} {g : α → List β} (hf : PT f) (hg : PT g) : PT fun a => f a :: g a :=
  comp (f := fun p : β × List β => p.1 :: p.2) (expr (fun m => .var m) _ 1 (fun m s a h => h)
    (fun _ => le_rfl) (PB.self.mono fun a => by obtain ⟨a, b⟩ := a; simp)) (hf.pair hg)
theorem tail {f : α → List β} (hf : PT f) : PT fun a => (f a).tail :=
  comp (f := fun l : List β => l.tail) (expr (fun m => .tl (.var m)) _ 2
    (fun m s a h => by cases a <;> simp [Expr.eval, h, enc, encList]) (fun _ => le_rfl)
    (PB.self.mono fun a => by cases a <;> simp; omega)) hf

theorem ite {b : α → Bool} {f g : α → β} (hb : PT b) (hf : PT f) (hg : PT g) :
    PT fun a => if b a then f a else g a := by
  obtain ⟨⟨k, hk⟩, -⟩ := hb
  obtain ⟨⟨l, hl⟩, ha⟩ := hf
  obtain ⟨⟨l', hl'⟩, ha'⟩ := hg
  obtain ⟨p, hp⟩ := poly_add k l
  obtain ⟨p', hp'⟩ := poly_add p l'
  obtain ⟨p1, hp1⟩ := poly_add p' 20
  refine ⟨⟨p1, fun m => ?_⟩, (ha.add ha').mono fun a => by split_ifs <;> omega⟩
  obtain ⟨c, hc⟩ := hk (m + 1)
  obtain ⟨d, hd⟩ := hl m
  obtain ⟨d', hd'⟩ := hl' m
  refine ⟨.seq (.assign (m + 1) (.var m)) (.seq c (.seq (.assign (m + 1) (.cons (.var (m + 1)) (.cons .nil .nil)))
    (.seq (.loop (.hd (.var (m + 1))) (.seq d (.assign (m + 1) .nil)))
      (.loop (.var (m + 1)) (.seq d' (.assign (m + 1) .nil)))))), fun s x hx => ?_⟩
  obtain ⟨s1, t1, r1, v1, f1, b1⟩ := hc (Function.update s (m + 1) (s m)) x (by simp [hx])
  have e1 : s1 m = enc x := by rw [f1 m (by omega)]; simp [Function.update, hx]
  have h1 := hp (esz x)
  have h2 := hp' (esz x)
  have h3 := hp1 (esz x)
  have h5 := big (esz_pos x)
  set s2 := Function.update s1 (m + 1) (.node (enc (b x)) (.node .nil .nil)) with hs2
  have R1 : Runs (.assign (m + 1) (.var m)) s (Function.update s (m + 1) (s m)) 2 := Runs.assign _ _ _
  have R2 : Runs (.assign (m + 1) (.cons (.var (m + 1)) (.cons .nil .nil))) s1 s2 6 := by
    have := Runs.assign (m + 1) (.cons (.var (m + 1)) (.cons .nil .nil)) s1
    simpa [Expr.eval, Expr.cost, v1] using this
  have e2 : s2 m = enc x := by rw [hs2, Function.update_of_ne (by omega), e1]
  have fr : ∀ i < m, s2 i = s i := fun i hi => by
    rw [hs2, Function.update_of_ne (by omega), f1 i (by omega), Function.update_of_ne (by omega)]
  have e3 : s2 (m + 1) = .node (enc (b x)) (.node .nil .nil) := by rw [hs2, Function.update_self]
  cases hbx : b x
  · obtain ⟨s3, t3, r3, v3, f3, b3⟩ := hd' s2 x e2
    refine ⟨Function.update s3 (m + 1) .nil, _, R1.seq (r1.seq (R2.seq ((Runs.done ?_).seq
      (Runs.step ?_ (r3.seq (Runs.assign (m + 1) .nil s3)) (Runs.done ?_))))), ?_, ?_, ?_⟩
    · simp [Expr.eval, e3, hbx, enc]
    · simp [Expr.eval, e3]
    · simp [Expr.eval]
    · rw [Function.update_of_ne (by omega), v3]; simp
    · intro i hi
      rw [Function.update_of_ne (by omega), f3 i hi, fr i hi]
    · simp only [Expr.cost]; omega
  · obtain ⟨s3, t3, r3, v3, f3, b3⟩ := hd s2 x e2
    refine ⟨Function.update s3 (m + 1) .nil, _, R1.seq (r1.seq (R2.seq ((Runs.step ?_
      (r3.seq (Runs.assign (m + 1) .nil s3)) (Runs.done ?_)).seq (Runs.done ?_)))), ?_, ?_, ?_⟩
    · simp [Expr.eval, e3, hbx, enc]
    · simp [Expr.eval]
    · simp [Expr.eval]
    · rw [Function.update_of_ne (by omega), v3]; simp
    · intro i hi
      rw [Function.update_of_ne (by omega), f3 i hi, fr i hi]
    · simp only [Expr.cost]; omega

theorem isEmpty {f : α → List β} (hf : PT f) : PT fun a => (f a).isEmpty := by
  have h : PT fun l : List β => decide (l ≠ []) := by
    -- a nonempty list is a node; normalise it to the code of `true`
    refine ⟨⟨20, fun m => ⟨.seq (.assign (m + 1) (.var m)) (.seq (.assign m .nil) (.loop (.var (m + 1))
      (.seq (.assign m (.cons .nil .nil)) (.assign (m + 1) .nil)))), fun s l hl => ?_⟩⟩,
      (PB.const 3).mono fun _ => esz_bool _⟩
    have h5 := big (esz_pos l)
    cases l with
    | nil =>
      refine ⟨_, _, (Runs.assign _ _ s).seq ((Runs.assign _ _ _).seq (Runs.done ?_)), ?_, ?_, ?_⟩
      · simp [Expr.eval, hl, enc, encList]
      · simp [Expr.eval, enc]
      · intro i hi; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · simp only [Expr.cost]; omega
    | cons a l =>
      refine ⟨_, _, (Runs.assign _ _ s).seq ((Runs.assign _ _ _).seq (Runs.step ?_ ((Runs.assign _ _ _).seq
        (Runs.assign _ _ _)) (Runs.done ?_))), ?_, ?_, ?_⟩
      · simp [Expr.eval, hl, enc, encList]
      · simp [Expr.eval]
      · simp [Expr.eval, enc]
      · intro i hi
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · simp only [Expr.cost]; omega
  refine congr (ite (h.comp hf) (const false) (const true)) fun a => ?_
  cases f a <;> simp

/-- bounded fold; the step sees the parameters -/
theorem foldl {l : α → List β} {i : α → σ} {g : α → β → σ → σ} (hl : PT l) (hi : PT i)
    (hg : PT fun x : α × β × σ => g x.1 x.2.1 x.2.2)
    (B : ∃ b : α → ℕ, PB b ∧ ∀ a p, p <+: l a → esz (p.foldl (fun s x => g a x s) (i a)) ≤ b a) :
    PT fun a => (l a).foldl (fun s x => g a x s) (i a) := by
  obtain ⟨b, hbb, hb⟩ := B
  refine ⟨?_, hbb.mono fun a => hb a _ (List.prefix_refl _)⟩
  obtain ⟨⟨k1, h1⟩, -⟩ := hl.pair hi
  obtain ⟨k2, h2⟩ := hl.pb
  obtain ⟨⟨k3, h3⟩, -⟩ := hg
  obtain ⟨kB, hB⟩ : PB fun a => esz a + (k2 * (esz a + 1) ^ k2 + b a) + 2 :=
    (PB.self.add (PB.add ⟨k2, fun _ => le_rfl⟩ hbb)).add (PB.const 2)
  obtain ⟨p2, hp2⟩ := poly_comp kB k3
  obtain ⟨p3, hp3⟩ := poly_add p2 20
  obtain ⟨p4, hp4⟩ := poly_mul k2 p3
  obtain ⟨p5, hp5⟩ := poly_add k1 p4
  obtain ⟨p6, hp6⟩ := poly_add p5 20
  refine ⟨p6, fun m => ?_⟩
  obtain ⟨c, hc⟩ := h1 (m + 1)
  obtain ⟨d, hd⟩ := h3 (m + 3)
  -- m: input, m+1: accumulator, m+2: rest of the list, m+3: work
  let body : Cmd := .seq (.assign (m + 3) (.cons (.var m) (.cons (.hd (.var (m + 2))) (.var (m + 1)))))
    (.seq d (.seq (.assign (m + 1) (.var (m + 3))) (.assign (m + 2) (.tl (.var (m + 2))))))
  refine ⟨.seq (.assign (m + 1) (.var m)) (.seq c (.seq (.assign (m + 2) (.hd (.var (m + 1))))
    (.seq (.assign (m + 1) (.tl (.var (m + 1)))) (.seq (.loop (.var (m + 2)) body)
      (.assign m (.var (m + 1))))))), fun s a ha => ?_⟩
  have hS : 1 ≤ esz a := esz_pos a
  set S := esz a with hSd
  have h5 := big hS
  have key : ∀ (r p : List β) (s1 : Store), p ++ r = l a → s1 m = enc a →
      s1 (m + 2) = enc r → s1 (m + 1) = enc (p.foldl (fun s x => g a x s) (i a)) →
      ∃ s' t, Runs (.loop (.var (m + 2)) body) s1 s' t ∧
        s' (m + 1) = enc ((l a).foldl (fun s x => g a x s) (i a)) ∧ (∀ i < m, s' i = s1 i) ∧
        t ≤ 2 + r.length * (p3 * (S + 1) ^ p3) := by
    intro r
    induction r with
    | nil =>
      intro p s1 e1 e0 e2 e3
      refine ⟨s1, _, Runs.done (by simp [Expr.eval, e2, enc, encList]), ?_, fun _ _ => rfl, by simp [Expr.cost]⟩
      rw [e3, ← e1]; simp
    | cons h r ih =>
      intro p s1 e1 e0 e2 e3
      set A := p.foldl (fun s x => g a x s) (i a) with hA
      have hAs : esz A ≤ b a := hb _ _ ⟨_, e1⟩
      obtain ⟨s2, t2, r2, v2, f2, b2⟩ := hd (Function.update s1 (m + 3) (enc (a, h, A))) (a, h, A) (by simp)
      have x1 : s2 (m + 2) = enc (h :: r) := by
        rw [f2 _ (by omega), Function.update_of_ne (by omega), e2]
      have x0 : s2 m = enc a := by rw [f2 _ (by omega), Function.update_of_ne (by omega), e0]
      have x2 : ∀ i < m, s2 i = s1 i := fun i hi => by
        rw [f2 _ (by omega), Function.update_of_ne (by omega)]
      set s3 := Function.update (Function.update s2 (m + 1) (s2 (m + 3))) (m + 2) (enc r) with hs3
      have R1 : Runs (.assign (m + 3) (.cons (.var m) (.cons (.hd (.var (m + 2))) (.var (m + 1))))) s1
          (Function.update s1 (m + 3) (enc (a, h, A))) 7 := by
        have := Runs.assign (m + 3) (.cons (.var m) (.cons (.hd (.var (m + 2))) (.var (m + 1)))) s1
        simpa [Expr.eval, Expr.cost, e0, e2, e3, enc, encList] using this
      have R3 : Runs (.assign (m + 1) (.var (m + 3))) s2 (Function.update s2 (m + 1) (s2 (m + 3))) 2 :=
        Runs.assign _ _ _
      have R4 : Runs (.assign (m + 2) (.tl (.var (m + 2)))) (Function.update s2 (m + 1) (s2 (m + 3))) s3 3 := by
        have := Runs.assign (m + 2) (.tl (.var (m + 2))) (Function.update s2 (m + 1) (s2 (m + 3)))
        rw [hs3]; simpa [Expr.eval, Expr.cost, x1, enc, encList] using this
      obtain ⟨s4, t4, r4, v4, f4, b4⟩ := ih (p ++ [h]) s3 (by rw [← e1]; simp)
        (by rw [hs3, Function.update_of_ne (by omega), Function.update_of_ne (by omega), x0])
        (by rw [hs3, Function.update_self])
        (by rw [hs3, Function.update_of_ne (by omega), Function.update_self, v2, List.foldl_append]; rfl)
      refine ⟨s4, _, Runs.step (by simp [Expr.eval, e2, enc, encList]) (R1.seq (r2.seq (R3.seq R4))) r4, v4, ?_, ?_⟩
      · intro i hi
        rw [f4 i hi, hs3, Function.update_of_ne (by omega), Function.update_of_ne (by omega), x2 i hi]
      · have y1 : esz (a, h, A) ≤ kB * (S + 1) ^ kB := by
          have z1 := hB a
          have z2 := h2 a
          have z3 := esz_mem (show h ∈ l a by rw [← e1]; simp)
          simp only [esz_pair]
          simp only [← hSd] at z1 z2 ⊢
          omega
        have y2 := b2.trans (hp2 S _ hS y1)
        have y3 := hp3 S
        simp only [List.length_cons, Nat.succ_mul, Expr.cost]
        omega
  obtain ⟨s1, t1, r1, v1, f1, b1⟩ := hc (Function.update s (m + 1) (s m)) a (by simp [ha])
  have w0 : s1 m = enc a := by rw [f1 m (by omega), Function.update_of_ne (by omega), ha]
  have R0 : Runs (.assign (m + 1) (.var m)) s (Function.update s (m + 1) (s m)) 2 := Runs.assign _ _ _
  have R2 : Runs (.assign (m + 2) (.hd (.var (m + 1)))) s1 (Function.update s1 (m + 2) (enc (l a))) 3 := by
    have := Runs.assign (m + 2) (.hd (.var (m + 1))) s1
    simpa [Expr.eval, Expr.cost, v1, enc] using this
  have R3 : Runs (.assign (m + 1) (.tl (.var (m + 1)))) (Function.update s1 (m + 2) (enc (l a)))
      (Function.update (Function.update s1 (m + 2) (enc (l a))) (m + 1) (enc (i a))) 3 := by
    have := Runs.assign (m + 1) (.tl (.var (m + 1))) (Function.update s1 (m + 2) (enc (l a)))
    simpa [Expr.eval, Expr.cost, v1, enc] using this
  obtain ⟨s4, t4, r4, v4, f4, b4⟩ := key (l a) []
    (Function.update (Function.update s1 (m + 2) (enc (l a))) (m + 1) (enc (i a))) rfl
    (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), w0])
    (by rw [Function.update_of_ne (by omega), Function.update_self]) (by rw [Function.update_self]; rfl)
  refine ⟨_, _, R0.seq (r1.seq (R2.seq (R3.seq (r4.seq (Runs.assign m (.var (m + 1)) s4))))), ?_, ?_, ?_⟩
  · rw [Function.update_self]; exact v4
  · intro i hi
    rw [Function.update_of_ne (by omega), f4 i hi, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), f1 i (by omega), Function.update_of_ne (by omega)]
  · have y0 := esz_length (l a)
    have y1 : (l a).length * (p3 * (S + 1) ^ p3) ≤ p4 * (S + 1) ^ p4 :=
      (Nat.mul_le_mul_right _ (show (l a).length ≤ _ by have := h2 a; simp only [← hSd] at this; omega)).trans (hp4 S)
    have y2 := hp5 S
    have y3 := hp6 S
    have y4 : t1 ≤ k1 * (S + 1) ^ k1 := b1
    simp only [Expr.cost]
    omega

end PT

end

end Grammar
