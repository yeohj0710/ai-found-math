import Grammar.PTauto
import Grammar.Colour

/-! # The program, part 1: partitions as lists of heights

`h` is the list of the heights of the positions `0, …, n`, and `c` the list of the cuts of one level. -/

namespace Grammar
open Enc

abbrev Lb := List (ℕ × ℕ)

section defs

/-- the label of `[p, p+l)` -/
def lbl (T h : List ℕ) (p l : ℕ) : Lb := (List.range l).map fun i => (T.getD (p + i) 0, h.getD (p + i) 0)

/-- the cuts of level `q` -/
def lvl (q n : ℕ) (h : List ℕ) : List ℕ := (List.range (n + 1)).filter fun p => decide (q + 1 ≤ h.getD p 0)

/-- the next cut -/
def nxc (c : List ℕ) (p : ℕ) : ℕ := (c.filter fun y => decide (p < y)).headD (p + 1)

def pts (c : List ℕ) (p k : ℕ) : ℕ := (List.range k).foldl (fun s _ => nxc c s) p

def actB (n u : ℕ) (c : List ℕ) (y : ℕ) : Bool := decide (y < n) && decide (nxc c y - y ≤ u)

def remR (T h : List ℕ) (n u : ℕ) (c : List ℕ) (p : ℕ) : Bool :=
  actB n u c p && c.any fun y => decide (y < p) && decide (nxc c y = p) && actB n u c y &&
    decide (lbl T h y (p - y) = lbl T h p (nxc c p - p))

def rkB (L O : List Lb) (x : Lb) : ℕ := idxB x L + cond (memB x O) L.length 0

def remG (T h : List ℕ) (n u : ℕ) (c : List ℕ) (L O : List Lb) (p : ℕ) : Bool :=
  actB n u c p && c.any fun y => decide (y < p) && decide (nxc c y = p) && actB n u c y &&
    !(actB n u c (nxc c p) &&
      (decide (rkB L O (lbl T h p (nxc c p - p)) < rkB L O (lbl T h y (p - y))) &&
       decide (rkB L O (lbl T h p (nxc c p - p)) < rkB L O (lbl T h (nxc c p) (nxc c (nxc c p) - nxc c p)))))

/-- the heights of the next level -/
def hn (n q : ℕ) (h : List ℕ) (rem : ℕ → Bool) : List ℕ :=
  (List.range (n + 1)).map fun p => cond (decide (h.getD p 0 = q + 1) && !rem p) (q + 2) (h.getD p 0)

/-- the labels of a level -/
def labs (T h : List ℕ) (n : ℕ) (c : List ℕ) : List Lb :=
  ddp ((c.filter fun p => decide (p < n)).map fun p => lbl T h p (nxc c p - p))

/-- the sequences of at most `W` labels -/
def sqs (T h : List ℕ) (n : ℕ) (c : List ℕ) (W : ℕ) : List (List Lb) :=
  ddp ((c.filter fun p => decide (p < n)).flatMap fun p => (List.range (W + 1)).flatMap fun k =>
    cond (decide (2 ≤ k) && decide (pts c p k ≤ n))
      [(List.range k).map fun i => lbl T h (pts c p i) (nxc c (pts c p i) - pts c p i)] [])

/-- weights of the sequences -/
def wtB (w Z k : ℕ) : ℕ := cond (decide (k < w)) (k * k * k) Z

def hfB (k : ℕ) : ℕ := (k + 1) / 2

def patsB (w : ℕ) (b : Bool) (a : List Lb) : List (ℕ × List (Lb × Bool)) :=
  cond (decide (ddp a = a)) ((List.range (a.length + 1)).map fun i =>
    (w, (List.range a.length).flatMap fun t => ((a.drop t).take 1).map fun x => (x, cond (decide (i ≤ t)) b (!b)))) []

def clsB (w Z : ℕ) (seqs : List (List Lb)) : List (ℕ × List (Lb × Bool)) :=
  seqs.flatMap fun a => patsB (wtB w Z a.length) true (a.take (hfB a.length)) ++
    patsB (wtB w Z a.length) false (a.drop (a.length - hfB a.length))

def cvalB (pw : List ℕ) (A O : List Lb) (c : ℕ × List (Lb × Bool)) : ℕ :=
  cond (c.2.all fun y => !memB y.1 A || decide (memB y.1 O = y.2))
    (c.1 * pw.getD (c.2.filter fun y => !memB y.1 A).length 0) 0

def potB (pw : List ℕ) (cs : List (ℕ × List (Lb × Bool))) (A O : List Lb) : ℕ := (cs.map fun c => cvalB pw A O c).sum

def greedyB (pw : List ℕ) (cs : List (ℕ × List (Lb × Bool))) (L : List Lb) : List Lb :=
  (L.foldl (fun (s : List Lb × List Lb) x =>
    (x :: s.1, cond (decide (potB pw cs (x :: s.1) (x :: s.2) ≤ potB pw cs (x :: s.1) s.2)) (x :: s.2) s.2)) ([], [])).2

/-- the labels with colour `true` -/
def colB (T h : List ℕ) (n : ℕ) (c : List ℕ) (pw : List ℕ) (M Z : ℕ) (L : List Lb) : List Lb :=
  greedyB pw (clsB (2 * M) Z (sqs T h n c (2 * M))) L

/-- the run pass -/
def oddH (T : List ℕ) (n u j : ℕ) (h : List ℕ) : List ℕ := hn n (2 * j) h fun p => remR T h n u (lvl (2 * j) n h) p

/-- the group pass -/
def evH (T : List ℕ) (n u j : ℕ) (pw : List ℕ) (M Z : ℕ) (h : List ℕ) : List ℕ :=
  hn n (2 * j + 1) h fun p => remG T h n u (lvl (2 * j + 1) n h) (labs T h n (lvl (2 * j + 1) n h))
    (colB T h n (lvl (2 * j + 1) n h) pw M Z (labs T h n (lvl (2 * j + 1) n h))) p

def uB (P j : ℕ) : ℕ := cpow P 3 j / cpow P 2 j

/-- the heights at level `2j` -/
def hs (T : List ℕ) (n P : ℕ) (pw : List ℕ) (M Z j : ℕ) : List ℕ :=
  (List.range j).foldl (fun h i => evH T n (uB P i) i pw M Z (oddH T n (uB P i) i h)) (List.replicate (n + 1) 1)

end defs

/-! ## Polynomial time -/

section
variable {α : Type} [Enc α] {T h c pw : α → List ℕ} {n u p l q j k M Z w P : α → ℕ} {L O : α → List Lb}

@[fun_prop] theorem PT.lbl (hT : PT T) (hh : PT h) (hp : PT p) (hl : PT l) : PT fun a => lbl (T a) (h a) (p a) (l a) := by
  unfold Grammar.lbl; fun_prop
@[fun_prop] theorem PT.lvl (hq : PT q) (hn : PT n) (hh : PT h) : PT fun a => lvl (q a) (n a) (h a) := by
  unfold Grammar.lvl; fun_prop
@[fun_prop] theorem PT.nxc (hc : PT c) (hp : PT p) : PT fun a => nxc (c a) (p a) := by unfold Grammar.nxc; fun_prop

theorem nx_le (c : List ℕ) (p : ℕ) : esz (nxc c p) ≤ esz p + (esz c + 2) := by
  unfold nxc
  rcases h : c.filter fun y => decide (p < y) with _ | ⟨y, l⟩
  · have := esz_pos c; simp; omega
  · have : y ∈ c := List.mem_of_mem_filter (p := fun y => decide (p < y)) (by rw [h]; simp)
    have := esz_mem this
    simp only [List.headD_cons]; omega

@[fun_prop] theorem PT.pts (hc : PT c) (hp : PT p) (hk : PT k) : PT fun a => pts (c a) (p a) (k a) := by
  unfold Grammar.pts
  exact PT.foldl_add (g := fun a _ s => Grammar.nxc (c a) s) hk.range hp (by fun_prop)
    ⟨fun a => esz (c a) + 2, hc.pb.add (PB.const 2), fun a _ _ s => nx_le _ _⟩
@[fun_prop] theorem PT.actB (hn : PT n) (hu : PT u) (hc : PT c) (hp : PT p) : PT fun a => actB (n a) (u a) (c a) (p a) := by
  unfold Grammar.actB; fun_prop
@[fun_prop] theorem PT.remR (hT : PT T) (hh : PT h) (hn : PT n) (hu : PT u) (hc : PT c) (hp : PT p) :
    PT fun a => remR (T a) (h a) (n a) (u a) (c a) (p a) := by unfold Grammar.remR; fun_prop
@[fun_prop] theorem PT.rkB {x : α → Lb} (hL : PT L) (hO : PT O) (hx : PT x) : PT fun a => rkB (L a) (O a) (x a) := by
  unfold Grammar.rkB; fun_prop
@[fun_prop] theorem PT.remG (hT : PT T) (hh : PT h) (hn : PT n) (hu : PT u) (hc : PT c) (hL : PT L) (hO : PT O) (hp : PT p) :
    PT fun a => remG (T a) (h a) (n a) (u a) (c a) (L a) (O a) (p a) := by unfold Grammar.remG; fun_prop
@[fun_prop] theorem PT.hn {rem : α → ℕ → Bool} (hn' : PT n) (hq : PT q) (hh : PT h) (hr : PT fun x : α × ℕ => rem x.1 x.2) :
    PT fun a => hn (n a) (q a) (h a) (rem a) := by unfold Grammar.hn; fun_prop
@[fun_prop] theorem PT.labs (hT : PT T) (hh : PT h) (hn : PT n) (hc : PT c) : PT fun a => labs (T a) (h a) (n a) (c a) := by
  unfold Grammar.labs; fun_prop
@[fun_prop] theorem PT.sqs (hT : PT T) (hh : PT h) (hn : PT n) (hc : PT c) (hw : PT w) :
    PT fun a => sqs (T a) (h a) (n a) (c a) (w a) := by unfold Grammar.sqs; fun_prop
@[fun_prop] theorem PT.wtB (hw : PT w) (hZ : PT Z) (hk : PT k) : PT fun a => wtB (w a) (Z a) (k a) := by
  unfold Grammar.wtB; fun_prop
@[fun_prop] theorem PT.hfB (hk : PT k) : PT fun a => hfB (k a) := by unfold Grammar.hfB; fun_prop
@[fun_prop] theorem PT.patsB {b : α → Bool} (hw : PT w) (hb : PT b) (hL : PT L) : PT fun a => patsB (w a) (b a) (L a) := by
  unfold Grammar.patsB; fun_prop
@[fun_prop] theorem PT.clsB {s : α → List (List Lb)} (hw : PT w) (hZ : PT Z) (hs : PT s) :
    PT fun a => clsB (w a) (Z a) (s a) := by unfold Grammar.clsB; fun_prop
@[fun_prop] theorem PT.cvalB {x : α → ℕ × List (Lb × Bool)} (hp : PT pw) (hL : PT L) (hO : PT O) (hx : PT x) :
    PT fun a => cvalB (pw a) (L a) (O a) (x a) := by unfold Grammar.cvalB; fun_prop
@[fun_prop] theorem PT.potB {x : α → List (ℕ × List (Lb × Bool))} (hp : PT pw) (hx : PT x) (hL : PT L) (hO : PT O) :
    PT fun a => potB (pw a) (x a) (L a) (O a) := by unfold Grammar.potB; fun_prop
@[fun_prop] theorem PT.greedyB {x : α → List (ℕ × List (Lb × Bool))} (hp : PT pw) (hx : PT x) (hL : PT L) :
    PT fun a => greedyB (pw a) (x a) (L a) := by
  unfold Grammar.greedyB
  refine PT.snd (PT.foldl_add (g := fun a x' (s : List Lb × List Lb) => (x' :: s.1, _root_.cond (decide
    (Grammar.potB (pw a) (x a) (x' :: s.1) (x' :: s.2) ≤ Grammar.potB (pw a) (x a) (x' :: s.1) s.2)) (x' :: s.2) s.2))
    hL (PT.const _) (by fun_prop) ⟨fun a => 2 * esz (L a), (PB.const 2).mul hL.pb, fun a x' hx' s => ?_⟩)
  have := esz_mem hx'
  obtain ⟨s1, s2⟩ := s
  generalize decide (Grammar.potB (pw a) (x a) (x' :: s1) (x' :: s2) ≤ Grammar.potB (pw a) (x a) (x' :: s1) s2) = b
  cases b <;> simp <;> omega
@[fun_prop] theorem PT.colB (hT : PT T) (hh : PT h) (hn : PT n) (hc : PT c) (hp : PT pw) (hM : PT M) (hZ : PT Z) (hL : PT L) :
    PT fun a => colB (T a) (h a) (n a) (c a) (pw a) (M a) (Z a) (L a) := by unfold Grammar.colB; fun_prop
@[fun_prop] theorem PT.oddH (hT : PT T) (hn : PT n) (hu : PT u) (hj : PT j) (hh : PT h) :
    PT fun a => oddH (T a) (n a) (u a) (j a) (h a) := by unfold Grammar.oddH; fun_prop
@[fun_prop] theorem PT.evH (hT : PT T) (hn : PT n) (hu : PT u) (hj : PT j) (hp : PT pw) (hM : PT M) (hZ : PT Z) (hh : PT h) :
    PT fun a => evH (T a) (n a) (u a) (j a) (pw a) (M a) (Z a) (h a) := by unfold Grammar.evH; fun_prop
@[fun_prop] theorem PT.uB (hP : PT P) (hj : PT j) : PT fun a => uB (P a) (j a) := by unfold Grammar.uB; fun_prop

theorem sum_getD (h : List ℕ) (N : ℕ) : ((List.range N).map fun p => h.getD p 0).sum ≤ h.sum := by
  induction h generalizing N with
  | nil => simp
  | cons a h ih =>
    rcases N with _ | N
    · simp
    · rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, List.sum_cons]
      exact Nat.add_le_add (by simp) (by simpa [Function.comp_def] using ih N)

theorem esz_nats (l : List ℕ) : esz l = 2 * l.sum + 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [esz_cons, ih, esz_nat]; simp; omega

theorem hn_le (n q : ℕ) (h : List ℕ) (rem : ℕ → Bool) : esz (hn n q h rem) ≤ esz h + (n + 1) * (2 * q + 8) := by
  unfold hn
  rw [esz_nats, esz_nats, List.length_map, List.length_range]
  have h1 : ((List.range (n + 1)).map fun p => cond (decide (h.getD p 0 = q + 1) && !rem p) (q + 2) (h.getD p 0)).sum ≤
      ((List.range (n + 1)).map fun p => h.getD p 0 + (q + 2)).sum := by
    refine List.sum_le_sum fun p _ => ?_
    cases (decide (h.getD p 0 = q + 1) && !rem p) <;> simp only [cond_true, cond_false] <;> omega
  rw [List.sum_map_add] at h1
  have h2 := sum_getD h (n + 1)
  simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at h1
  nlinarith

@[fun_prop] theorem PT.hs (hT : PT T) (hn : PT n) (hP : PT P) (hp : PT pw) (hM : PT M) (hZ : PT Z) (hj : PT j) :
    PT fun a => hs (T a) (n a) (P a) (pw a) (M a) (Z a) (j a) := by
  unfold Grammar.hs
  refine PT.foldl_add (g := fun a i h => Grammar.evH (T a) (n a) (Grammar.uB (P a) i) i (pw a) (M a) (Z a)
    (Grammar.oddH (T a) (n a) (Grammar.uB (P a) i) i h)) hj.range (by fun_prop) (by fun_prop)
    ⟨fun a => esz ((n a + 1) * (8 * j a + 20)), PT.pb (by fun_prop), fun a i hi s => ?_⟩
  have h1 := hn_le (n a) (2 * i) s fun p => Grammar.remR (T a) s (n a) (Grammar.uB (P a) i) (Grammar.lvl (2 * i) (n a) s) p
  unfold Grammar.evH
  refine (hn_le _ _ _ _).trans ?_
  unfold Grammar.oddH
  have hi := List.mem_range.1 hi
  simp only [esz_nat (_ * _)]
  nlinarith
end

end Grammar
