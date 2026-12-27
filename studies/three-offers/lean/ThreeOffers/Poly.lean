import ThreeOffers.Quadratic

/-! Integer polynomials as nested lists, evaluated by the kernel, and the sign test. -/

set_option linter.all false
namespace ThreeOffers
/-! Polynomials with integer coefficients as nested lists, computed by the kernel -/
def P : ℕ → Type
  | 0 => ℤ
  | n+1 => List (P n)

def addL {α : Type} (f : α → α → α) : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => f x y :: addL f xs ys
def add : (n : ℕ) → P n → P n → P n
  | 0 => fun a b => Int.add a b
  | n+1 => addL (add n)
def zero : (n : ℕ) → P n
  | 0 => (0 : ℤ)
  | _+1 => []
def mulL {α : Type} (f g : α → α → α) (z : α) : List α → List α → List α
  | [], _ => []
  | x :: xs, ys => addL g (ys.map (f x)) (z :: mulL f g z xs ys)
def mul : (n : ℕ) → P n → P n → P n
  | 0 => fun a b => Int.mul a b
  | n+1 => mulL (mul n) (add n) (zero n)
def con : (n : ℕ) → ℤ → P n
  | 0 => fun c => c
  | n+1 => fun c => [con n c]
def mapc : (n : ℕ) → (ℤ → ℤ) → P n → P n
  | 0 => fun f c => f c
  | n+1 => fun f l => l.map (mapc n f)
def nn : (n : ℕ) → P n → Bool
  | 0 => fun c => @decide (@LE.le ℤ _ 0 c) (Int.decLe 0 c)
  | n+1 => fun l => l.all (nn n)
/-- the variable number `i` -/
def var : (n : ℕ) → ℕ → P n
  | 0 => fun _ => (0:ℤ)
  | n+1 => fun i => if i = n then [zero n, con n 1] else [var n i]

def toR (c : ℤ) : ℝ := (c:ℝ)
def evL {α : Type} (e : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: l => e a + x * evL e x l
def ev (v : ℕ → ℝ) : (n : ℕ) → P n → ℝ
  | 0 => toR
  | n+1 => evL (ev v n) (v n)

variable {v : ℕ → ℝ}
lemma ev_addL {α : Type} {e : α → ℝ} {f : α → α → α} {x : ℝ} (h : ∀ a b, e (f a b) = e a + e b) :
    ∀ l m, evL e x (addL f l m) = evL e x l + evL e x m
  | [], ys => by simp [addL, evL]
  | x :: xs, [] => by simp [addL, evL]
  | x :: xs, y :: ys => by simp only [addL, evL, h, ev_addL h xs ys]; ring
lemma ev_add : ∀ (n : ℕ) (a b : P n), ev v n (add n a b) = ev v n a + ev v n b
  | 0, a, b => by show toR (Int.add a b) = toR a + toR b; exact Int.cast_add a b
  | n+1, a, b => ev_addL (ev_add n) a b
lemma ev_zero : ∀ n : ℕ, ev v n (zero n) = 0
  | 0 => by show toR 0 = 0; simp [toR]
  | n+1 => rfl
lemma ev_map {α : Type} {e : α → ℝ} {g : α → α} {x c : ℝ} (h : ∀ a, e (g a) = c * e a) : ∀ l, evL e x (l.map g) = c * evL e x l
  | [] => by simp [evL]
  | a :: l => by simp only [List.map_cons, evL, h, ev_map h l]; ring
lemma ev_mulL {α : Type} {e : α → ℝ} {f g : α → α → α} {z : α} {x : ℝ} (h : ∀ a b, e (f a b) = e a * e b) (h' : ∀ a b, e (g a b) = e a + e b)
    (hz : e z = 0) : ∀ l m, evL e x (mulL f g z l m) = evL e x l * evL e x m
  | [], ys => by simp [mulL, evL]
  | a :: xs, ys => by
    simp only [mulL, ev_addL h', ev_map (h a), evL, hz, ev_mulL h h' hz xs ys]; ring
lemma ev_mul : ∀ (n : ℕ) (a b : P n), ev v n (mul n a b) = ev v n a * ev v n b
  | 0, a, b => by show toR (Int.mul a b) = toR a * toR b; exact Int.cast_mul a b
  | n+1, a, b => ev_mulL (ev_mul n) (ev_add n) (ev_zero n) a b
lemma ev_con : ∀ (n : ℕ) (c : ℤ), ev v n (con n c) = c
  | 0, c => rfl
  | n+1, c => by show ev v n (con n c) + v n * 0 = c; rw [ev_con n c]; ring
lemma ev_var : ∀ (n i : ℕ), i < n → ev v n (var n i) = v i
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | n+1, i, h => by
    by_cases hi : i = n
    · subst hi
      have : var (i+1) i = [zero i, con i 1] := if_pos rfl
      rw [this]; show ev v i (zero i) + v i * (ev v i (con i 1) + v i * 0) = v i
      rw [ev_zero, ev_con]; simp
    · have : var (n+1) i = [var n i] := if_neg hi
      rw [this]; show ev v n (var n i) + v n * 0 = v i
      rw [ev_var n i (by omega)]; ring
lemma nn_evL {α : Type} {e : α → ℝ} {t : α → Bool} {x : ℝ} (hx : 0 ≤ x) (h : ∀ a, t a = true → 0 ≤ e a) :
    ∀ l, l.all t = true → 0 ≤ evL e x l
  | [], _ => le_refl _
  | a :: l, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    exact add_nonneg (h a hl.1) (mul_nonneg hx (nn_evL hx h l hl.2))
lemma nn_ev (hv : ∀ i, 0 ≤ v i) : ∀ (n : ℕ) (a : P n), nn n a = true → 0 ≤ ev v n a
  | 0, a, h => by
    have : @LE.le ℤ _ 0 a := @of_decide_eq_true _ (Int.decLe 0 a) h
    show (0:ℝ) ≤ toR a; exact Int.cast_nonneg this
  | n+1, a, h => nn_evL (hv n) (nn_ev hv n) a h

/-! the certificate -/
abbrev Q3 := P 3
def smul (c : ℤ) (a : Q3) : Q3 := mapc 3 (fun x => c * x) a
infixl:65 " ⊹ " => add 3
infixl:70 " ⋆ " => mul 3
def nc (c : ℤ) : Q3 := con 3 c
def sub (a b : Q3) : Q3 := a ⊹ (nc (-1) ⋆ b)
def NP (R q w U X J K : Q3) : Q3 :=
  let Q := R ⊹ q; let W := R ⊹ w; let L := Q ⊹ U; let Y := X ⊹ J; let T := Y ⊹ K
  let D := (Q ⋆ ((R ⋆ X) ⊹ (q ⋆ T))) ⊹ (w ⋆ ((Q ⋆ Y) ⊹ (U ⋆ T)))
  let li := ((((R ⋆ U) ⊹ (q ⋆ Q)) ⊹ (w ⋆ U)) ⋆ T) ⊹ ((w ⋆ Q) ⋆ Y) ⊹ ((R ⋆ Q) ⋆ (sub X (nc 3 ⋆ (T ⊹ Y))))
  (((((L ⋆ W) ⋆ li) ⊹ ((nc 4 ⋆ (R ⋆ R)) ⋆ (((Q ⋆ W) ⋆ (sub T J)) ⊹ (((L ⋆ W) ⊹ (Q ⋆ Q)) ⋆ J)))) ⋆ D))
    ⊹ ((((nc 4 ⋆ (R ⋆ R)) ⋆ (Q ⋆ Q)) ⋆ L) ⋆ (((R ⋆ X) ⊹ (q ⋆ T)) ⋆ X))
lemma ev_sub (a b : Q3) : ev v 3 (sub a b) = ev v 3 a - ev v 3 b := by
  unfold sub nc; rw [ev_add, ev_mul, ev_con]; push_cast; ring
lemma ev_NP (R q w U X J K : Q3) : ev v 3 (NP R q w U X J K) =
    NN (ev v 3 R) (ev v 3 q) (ev v 3 w) (ev v 3 U) (ev v 3 X) (ev v 3 J) (ev v 3 K) := by
  simp only [NP, NN, ev_add, ev_mul, ev_sub, nc, ev_con]; push_cast; ring
def negp (a : Q3) : Q3 := mapc 3 (fun x => if x < 0 then -x else 0) a
def check (R q w U : Q3) : Bool :=
  let A := NP R q w U (nc 1) (nc 0) (nc 0)
  let C := NP R q w U (nc 0) (nc 1) (nc 0)
  let E := NP R q w U (nc 0) (nc 0) (nc 1)
  let B := sub (NP R q w U (nc 1) (nc 1) (nc 0)) (A ⊹ C)
  let D := sub (NP R q w U (nc 1) (nc 0) (nc 1)) (A ⊹ E)
  let F := sub (NP R q w U (nc 0) (nc 1) (nc 1)) (C ⊹ E)
  let b := negp B; let d := negp D
  nn 3 A && nn 3 C && nn 3 E && nn 3 F && nn 3 b && nn 3 d && nn 3 (B ⊹ b) && nn 3 (D ⊹ d)
    && nn 3 (sub (nc 4 ⋆ (A ⋆ C)) (b ⋆ b)) && nn 3 (sub (nc 4 ⋆ (A ⋆ E)) (d ⋆ d)) && nn 3 (sub (nc 4 ⋆ (A ⋆ F)) (nc 2 ⋆ (b ⋆ d)))
theorem of_check (hv : ∀ i, 0 ≤ v i) (R q w U : Q3) (h : check R q w U = true) {X J K : ℝ} (hX : 0 ≤ X) (hJ : 0 ≤ J) (hK : 0 ≤ K) :
    0 ≤ NN (ev v 3 R) (ev v 3 q) (ev v 3 w) (ev v 3 U) X J K := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩ := h
  have b1 := nn_ev hv 3 _ a1; have b2 := nn_ev hv 3 _ a2; have b3 := nn_ev hv 3 _ a3; have b4 := nn_ev hv 3 _ a4
  have b5 := nn_ev hv 3 _ a5; have b6 := nn_ev hv 3 _ a6; have b7 := nn_ev hv 3 _ a7; have b8 := nn_ev hv 3 _ a8
  have b9 := nn_ev hv 3 _ a9; have b10 := nn_ev hv 3 _ a10; have b11 := nn_ev hv 3 _ a11
  clear a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  generalize negp _ = b at *
  generalize negp _ = d at *
  simp only [ev_sub, ev_add, ev_mul, ev_NP, nc, ev_con] at *
  push_cast at *
  generalize ev v 3 R = R at *; generalize ev v 3 q = q at *; generalize ev v 3 w = w at *; generalize ev v 3 U = U at *
  generalize ev v 3 b = β at *; generalize ev v 3 d = δ at *
  have key := quad (X := X) (J := J) (K := K) b1 b2 b3 b4 b5 b6 b7 b8 (by nlinarith) (by nlinarith) (by nlinarith) hX hJ hK
  refine key.trans (le_of_eq ?_)
  unfold NN; ring
end ThreeOffers
