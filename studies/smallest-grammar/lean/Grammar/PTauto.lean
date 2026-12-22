import Grammar.PolyLib

/-! # Automation for `PT`, and more list functions -/

namespace Grammar
open Enc
attribute [fun_prop] PT
attribute [fun_prop] PT.id PT.const PT.comp PT.pair PT.fst PT.snd PT.cons PT.tail PT.isEmpty PT.headD PT.not PT.and
  PT.or PT.reverse PT.append PT.flatMap PT.map PT.filter PT.all PT.any PT.length PT.succ PT.pred PT.add PT.mul PT.sub
  PT.le PT.lt PT.range PT.sum PT.eq

variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

@[fun_prop] theorem PT.cond {b : α → Bool} {f g : α → β} (hb : PT b) (hf : PT f) (hg : PT g) :
    PT fun a => cond (b a) (f a) (g a) := (hb.ite hf hg).congr fun a => by cases b a <;> rfl

/-- a fold whose states have a polynomial size -/
theorem PT.foldl' {σ : Type} [Enc σ] {l : α → List β} {i : α → σ} {g : α → β → σ → σ} (hl : PT l) (hi : PT i)
    (hg : PT fun x : α × β × σ => g x.1 x.2.1 x.2.2) (b : α → ℕ) (hb : PT b)
    (B : ∀ a p, p <+: l a → esz (p.foldl (fun s x => g a x s) (i a)) ≤ b a) :
    PT fun a => (l a).foldl (fun s x => g a x s) (i a) :=
  PT.foldl hl hi hg ⟨b, hb.pb.mono fun a => by rw [esz_nat]; omega, B⟩

@[fun_prop] theorem PT.drop {f : α → List β} {g : α → ℕ} (hf : PT f) (hg : PT g) : PT fun a => (f a).drop (g a) := by
  refine (PT.foldl_add (g := fun _ (_ : ℕ) (s : List β) => s.tail) hg.range hf (by fun_prop)
    ⟨fun _ => 0, PB.const 0, fun a x _ s => by simpa using esz_sublist (List.tail_sublist s)⟩).congr fun a => ?_
  generalize f a = l
  generalize g a = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp

@[fun_prop] theorem PT.take {f : α → List β} {g : α → ℕ} (hf : PT f) (hg : PT g) : PT fun a => (f a).take (g a) :=
  (show PT fun a => ((f a).reverse.drop ((f a).length - g a)).reverse by fun_prop).congr fun a => by
    rw [List.drop_reverse, List.reverse_reverse]
    rcases Nat.le_total (g a) (f a).length with h | h
    · congr 1; omega
    · rw [List.take_of_length_le (by omega), List.take_of_length_le h]

@[fun_prop] theorem PT.getD {f : α → List β} {g : α → ℕ} {d : α → β} (hf : PT f) (hg : PT g) (hd : PT d) :
    PT fun a => (f a).getD (g a) (d a) :=
  (show PT fun a => ((f a).drop (g a)).headD (d a) by fun_prop).congr fun a => by
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

@[fun_prop] theorem PT.replicate {f : α → ℕ} {g : α → β} (hf : PT f) (hg : PT g) :
    PT fun a => List.replicate (f a) (g a) :=
  (show PT fun a => (List.range (f a)).map fun _ => g a by fun_prop).congr fun a => by simp

@[fun_prop] theorem PT.mem [DecidableEq β] [PEq β] {f : α → β} {g : α → List β} (hf : PT f) (hg : PT g) :
    PT fun a => decide (f a ∈ g a) :=
  (show PT fun a => (g a).any fun y => decide (f a = y) by fun_prop).congr fun a => by
    rw [Bool.eq_iff_iff]; simp

/-- number of leading indices with a property -/
theorem cnt_eq {P : ℕ → Bool} {N V : ℕ} (hV : V ≤ N) (h : ∀ i, i < N → (P i = true ↔ i < V)) :
    ((List.range N).filter P).length = V := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hV
  rw [List.range_add, List.filter_append, List.length_append, List.filter_eq_self.2 fun i hi =>
    (h i (by have := List.mem_range.1 hi; omega)).2 (List.mem_range.1 hi), List.length_range,
    List.filter_eq_nil_iff.2 fun i hi => ?_]
  · simp
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    rw [h _ (by have := List.mem_range.1 hx; omega)]; omega

@[fun_prop] theorem PT.div {f g : α → ℕ} (hf : PT f) (hg : PT g) : PT fun a => f a / g a :=
  (show PT fun a => Bool.rec ((List.range (f a)).filter fun k => decide ((k + 1) * g a ≤ f a)).length 0
      (decide (g a = 0)) from
    (show PT fun a => _root_.cond (decide (g a = 0)) 0
      ((List.range (f a)).filter fun k => decide ((k + 1) * g a ≤ f a)).length by fun_prop).congr fun a => by
      cases decide (g a = 0) <;> rfl).congr fun a => by
    rcases Nat.eq_zero_or_pos (g a) with h | h
    · simp [h]
    · rw [decide_eq_false (by omega)]
      refine cnt_eq (Nat.div_le_self _ _) fun i _ => ?_
      rw [decide_eq_true_iff, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le h]

/-- `min (a^i) P` -/
def cpow (P a i : ℕ) : ℕ := (List.range i).foldl (fun s _ => cond (decide (a * s ≤ P)) (a * s) P) 1

theorem cpow_eq {P a : ℕ} (hP : 1 ≤ P) (ha : 1 ≤ a) (i : ℕ) : cpow P a i = min (a ^ i) P := by
  unfold cpow
  induction i with
  | zero => simp [hP]
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, pow_succ, mul_comm (a ^ i)]
    rcases Nat.le_total (a ^ i) P with h | h
    · rw [min_eq_left h]
      by_cases h2 : a * a ^ i ≤ P
      · rw [decide_eq_true h2, min_eq_left h2]; rfl
      · rw [decide_eq_false h2, min_eq_right (by omega)]; rfl
    · rw [min_eq_right h, min_eq_right (h.trans (Nat.le_mul_of_pos_left _ ha))]
      by_cases h2 : a * P ≤ P
      · rw [decide_eq_true h2]; exact le_antisymm h2 (Nat.le_mul_of_pos_left _ ha)
      · rw [decide_eq_false h2]; rfl

@[fun_prop] theorem PT.cpow {P a i : α → ℕ} (hP : PT P) (ha : PT a) (hi : PT i) : PT fun x => cpow (P x) (a x) (i x) := by
  unfold Grammar.cpow
  refine PT.foldl' (g := fun x _ s => _root_.cond (decide (a x * s ≤ P x)) (a x * s) (P x)) hi.range (PT.const 1)
    (by fun_prop) (fun x => 2 * (P x + 1) + 1) (by fun_prop) fun x p _ => ?_
  rw [esz_nat]
  have : p.foldl (fun s _ => _root_.cond (decide (a x * s ≤ P x)) (a x * s) (P x)) 1 ≤ P x + 1 := by
    induction p using List.reverseRecOn with
    | nil => simp
    | append_singleton p y ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases h : a x * (p.foldl (fun s _ => _root_.cond (decide (a x * s ≤ P x)) (a x * s) (P x)) 1) ≤ P x
      · rw [decide_eq_true h]; exact h.trans (Nat.le_succ _)
      · rw [decide_eq_false h]; exact Nat.le_succ _
  omega

/-- without repetitions -/
def ddp [DecidableEq β] (l : List β) : List β := l.foldl (fun s x => cond (decide (x ∈ s)) s (s ++ [x])) []

theorem ddp_spec [DecidableEq β] (l : List β) : (ddp l).Nodup ∧ (∀ x, x ∈ ddp l ↔ x ∈ l) ∧ (l.Nodup → ddp l = l) := by
  unfold ddp
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l y ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : y ∈ l.foldl (fun s x => cond (decide (x ∈ s)) s (s ++ [x])) []
    · rw [decide_eq_true h]
      refine ⟨h1, fun x => ?_, fun hn => ?_⟩
      · simp only [cond_true, h2, List.mem_append, List.mem_singleton]
        exact ⟨Or.inl, fun h' => h'.elim id fun e => e ▸ (h2 y).1 h⟩
      · exact absurd ((h2 y).1 h) fun h' => (List.nodup_append.1 hn).2.2 y h' y (by simp) rfl
    · rw [decide_eq_false h]
      refine ⟨?_, fun x => by simp only [cond_false, List.mem_append, h2], fun hn => ?_⟩
      · simp only [cond_false]
        exact List.nodup_append.2 ⟨h1, by simp, fun a ha b hb e => h (by
          rw [List.mem_singleton.1 hb] at e; exact e ▸ ha)⟩
      · simp only [cond_false]; rw [h3 (List.nodup_append.1 hn).1]

@[fun_prop] theorem PT.ddp [DecidableEq β] [PEq β] {f : α → List β} (hf : PT f) : PT fun a => ddp (f a) := by
  unfold Grammar.ddp
  refine PT.foldl_add (g := fun _ x (s : List β) => _root_.cond (decide (x ∈ s)) s (s ++ [x])) hf (PT.const [])
    (by fun_prop) ⟨fun a => esz (f a), hf.pb, fun a x hx s => ?_⟩
  have h1 := esz_mem hx
  have h2 := esz_append s [x]
  simp only [esz_cons, esz_nil] at h2
  cases decide (x ∈ s) <;> simp only [cond_true, cond_false] <;> omega

theorem nodup_iff [DecidableEq β] (l : List β) : l.Nodup ↔ ddp l = l :=
  ⟨(ddp_spec l).2.2, fun h => h ▸ (ddp_spec l).1⟩

@[fun_prop] theorem PT.idxOf [DecidableEq β] [PEq β] {f : α → β} {g : α → List β} (hf : PT f) (hg : PT g) :
    PT fun a => (g a).idxOf (f a) := by
  have h : PT fun a => ((g a).foldl (fun (s : Bool × ℕ) y => _root_.cond s.1 s (_root_.cond (decide (f a = y)) (true, s.2)
      (false, s.2 + 1))) (false, 0)).2 := by
    refine PT.snd (PT.foldl_add (g := fun a y (s : Bool × ℕ) => _root_.cond s.1 s (_root_.cond (decide (f a = y)) (true, s.2)
      (false, s.2 + 1))) hg (PT.const _) (by fun_prop) ⟨fun _ => 10, PB.const _, fun a x _ s => ?_⟩)
    obtain ⟨b, n⟩ := s
    cases b <;> cases decide (f a = x) <;> simp [esz_bool] <;> (have := esz_bool true; have := esz_bool false; omega)
  refine h.congr fun a => ?_
  generalize f a = x
  generalize g a = l
  have key : ∀ (l : List β) (n : ℕ), (l.foldl (fun (s : Bool × ℕ) y => _root_.cond s.1 s (_root_.cond (decide (x = y)) (true, s.2)
      (false, s.2 + 1))) (false, n)).2 = n + l.idxOf x := by
    intro l
    have stay : ∀ (l : List β) (n : ℕ), l.foldl (fun (s : Bool × ℕ) y => _root_.cond s.1 s (_root_.cond (decide (x = y)) (true, s.2)
      (false, s.2 + 1))) (true, n) = (true, n) := by
      intro l n; induction l with
      | nil => rfl
      | cons y l ih => exact ih
    induction l with
    | nil => intro n; simp
    | cons y l ih =>
      intro n
      rw [List.foldl_cons, List.idxOf_cons]
      by_cases h : x = y
      · subst h; simp only [cond_false, decide_true, cond_true, stay, beq_self_eq_true, if_true, add_zero]
      · have h' : (y == x) = false := by simpa using fun e : y = x => h e.symm
        simp only [cond_false, decide_eq_false h, ih, h', Bool.false_eq_true, if_false]; omega
  simpa using key l 0

def memB [DecidableEq β] (x : β) (l : List β) : Bool := l.any fun y => decide (x = y)

theorem memB_iff [DecidableEq β] {x : β} {l : List β} : memB x l = true ↔ x ∈ l := by simp [memB]

@[fun_prop] theorem PT.memB [DecidableEq β] [PEq β] {f : α → β} {g : α → List β} (hf : PT f) (hg : PT g) :
    PT fun a => memB (f a) (g a) := by unfold Grammar.memB; fun_prop

def idxB [DecidableEq β] (x : β) (l : List β) : ℕ := l.idxOf x

@[fun_prop] theorem PT.idxB [DecidableEq β] [PEq β] {f : α → β} {g : α → List β} (hf : PT f) (hg : PT g) :
    PT fun a => idxB (f a) (g a) := PT.idxOf hf hg

end Grammar
