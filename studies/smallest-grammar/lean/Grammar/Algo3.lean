import Grammar.Algo2

/-! # The program, part 3: the stages and the output

The constants `C0, c14, cP, cM, cZ` are fixed later. -/

namespace Grammar
open Enc

/-- the number of `i` with `K^i ≤ k` -/
def lgc (K k : ℕ) : ℕ := ((List.range k).filter fun i => decide (cpow (k + 1) K i ≤ k)).length

def sb (T : List ℕ) (p l : ℕ) : List ℕ := (T.drop p).take l

/-- `w^k` -/
def pwB (w : List ℕ) (k : ℕ) : List ℕ := (List.replicate k w).flatMap fun x => x

/-- `tcmds` with capped powers -/
def tcB (P K : ℕ) (x : List ℕ × ℕ) : List (List ℕ × List (List ℕ)) :=
  (x.1, []) :: (List.range x.2).flatMap fun i => (List.range K).map fun a => (pwB x.1 ((a + 1) * cpow P K i), [])

/-- the length of the block of level `q` at `x` -/
def bl (q n : ℕ) (h : List ℕ) (x : ℕ) : ℕ := nxc (lvl q n h) x - x

/-- the tables of a stage -/
def tblB (c14 : ℕ) (T : List ℕ) (n : ℕ) (h : List ℕ) (b K v : ℕ) : List (List ℕ × ℕ) :=
  (List.range b).flatMap fun i => ((lvl (2 * (b * v + i) + 1) n h).filter fun x => decide (x < n)).flatMap fun x =>
    cond (decide (c14 ≤ bl (2 * (b * v + i) + 1) n h x / bl (2 * (b * v + i)) n h x))
      [(sb T x (bl (2 * (b * v + i)) n h x), lgc K (bl (2 * (b * v + i) + 1) n h x / bl (2 * (b * v + i)) n h x))] []

/-- the parts of `[x, e)` between two cuts -/
def prts (T c : List ℕ) (x e : ℕ) : List (List ℕ) :=
  (c.filter fun y => decide (x ≤ y) && decide (y ≤ e)).flatMap fun y =>
    ((c.filter fun y => decide (x ≤ y) && decide (y ≤ e)).filter fun y' => decide (y < y')).map fun y' => sb T y (y' - y)

/-- the blocks of the next level -/
def cobB (T : List ℕ) (n : ℕ) (h : List ℕ) (b m v : ℕ) : List (List ℕ × List (List ℕ)) :=
  ((lvl (2 * (b * (v + 1))) n h).filter fun x => decide (x < n)).map fun x =>
    (sb T x (bl (2 * (b * (v + 1))) n h x), cond (decide (bl (2 * (b * (v + 1))) n h x ≤ m))
      (prts T (lvl (2 * (b * v)) n h) x (nxc (lvl (2 * (b * (v + 1))) n h) x)) [])

/-- `⌊(3/2)^e⌋ + 1` -/
def kB (P e : ℕ) : ℕ := cpow P 3 e / cpow P 2 e + 1

/-- the number of stages -/
def vB (P J n b : ℕ) : ℕ := ((List.range J).filter fun v => decide (b * (v + 1) ≤ J) &&
  decide (cpow P 3 (b * (v + 1)) ≤ n * cpow P 2 (b * (v + 1)))).length

/-- all commands for one `b` -/
def cmdsB (c14 : ℕ) (T : List ℕ) (n P J : ℕ) (h : List ℕ) (b : ℕ) : List (List ℕ × List (List ℕ)) :=
  (List.range (vB P J n b)).flatMap fun v =>
    (tblB c14 T n h b (kB P b) v).flatMap (tcB P (kB P b)) ++ cobB T n h b (kB P (b * (v + 2))) v

/-- the grammar for one `b` -/
def outB (C0 c14 : ℕ) (T : List ℕ) (n P J : ℕ) (h : List ℕ) (b : ℕ) : List (List (ℕ ⊕ ℕ)) :=
  (run C0 (cmdsB c14 T n P J h b) []).map (fun x => x.2) ++ [best (run C0 (cmdsB c14 T n P J h b) []) T]

def szB (G : List (List (ℕ ⊕ ℕ))) : ℕ := (G.map fun r => r.length).sum

/-- the smaller grammar -/
def minG (G : List (List (ℕ ⊕ ℕ))) (l : List (List (List (ℕ ⊕ ℕ)))) : List (List (ℕ ⊕ ℕ)) :=
  l.foldl (fun s x => cond (decide (szB x < szB s)) x s) G

def pP (cP n : ℕ) : ℕ := cP * ((n + 1) * (n + 1) * ((n + 1) * (n + 1)) * ((n + 1) * (n + 1) * ((n + 1) * (n + 1))))
def pJ (n : ℕ) : ℕ := 2 * lgc 2 n + 2
def pM (cM n : ℕ) : ℕ := 2 * lgc 2 n + cM
def pW (cP cM n : ℕ) : List ℕ := (List.range (pM cM n + 1)).map fun r => cpow (pP cP n) 2 (pM cM n - r)
def pH (cP cM cZ : ℕ) (T : List ℕ) (n : ℕ) : List ℕ :=
  hs T n (pP cP n) (pW cP cM n) (pM cM n) (cZ * n) (pJ n)

/-- the program -/
def prog (C0 c14 cP cM cZ : ℕ) (T : List ℕ) : List (List (ℕ ⊕ ℕ)) :=
  minG (outB C0 c14 T T.length (pP cP T.length) (pJ T.length) (pH cP cM cZ T T.length) 2)
    ((List.range (pJ T.length)).map fun b =>
      outB C0 c14 T T.length (pP cP T.length) (pJ T.length) (pH cP cM cZ T T.length) (b + 2))

section
variable {α : Type} [Enc α] {T h c w : α → List ℕ} {n P J K k b v m x e p l q : α → ℕ}

@[fun_prop] theorem pt_lgc (hK : PT K) (hk : PT k) : PT fun a => lgc (K a) (k a) := by unfold lgc; fun_prop
@[fun_prop] theorem pt_sb (hT : PT T) (hp : PT p) (hl : PT l) : PT fun a => sb (T a) (p a) (l a) := by unfold sb; fun_prop
@[fun_prop] theorem pt_pwB (hw : PT w) (hk : PT k) : PT fun a => pwB (w a) (k a) := by unfold pwB; fun_prop
@[fun_prop] theorem pt_tcB {y : α → List ℕ × ℕ} (hP : PT P) (hK : PT K) (hy : PT y) : PT fun a => tcB (P a) (K a) (y a) := by
  unfold tcB; fun_prop
@[fun_prop] theorem pt_bl (hq : PT q) (hn : PT n) (hh : PT h) (hx : PT x) : PT fun a => bl (q a) (n a) (h a) (x a) := by
  unfold bl; fun_prop
@[fun_prop] theorem pt_tblB (c14 : ℕ) (hT : PT T) (hn : PT n) (hh : PT h) (hb : PT b) (hK : PT K) (hv : PT v) :
    PT fun a => tblB c14 (T a) (n a) (h a) (b a) (K a) (v a) := by unfold tblB; fun_prop
@[fun_prop] theorem pt_prts (hT : PT T) (hc : PT c) (hx : PT x) (he : PT e) : PT fun a => prts (T a) (c a) (x a) (e a) := by
  unfold prts; fun_prop
@[fun_prop] theorem pt_cobB (hT : PT T) (hn : PT n) (hh : PT h) (hb : PT b) (hm : PT m) (hv : PT v) :
    PT fun a => cobB (T a) (n a) (h a) (b a) (m a) (v a) := by unfold cobB; fun_prop
@[fun_prop] theorem pt_kB (hP : PT P) (he : PT e) : PT fun a => kB (P a) (e a) := by unfold kB; fun_prop
@[fun_prop] theorem pt_vB (hP : PT P) (hJ : PT J) (hn : PT n) (hb : PT b) : PT fun a => vB (P a) (J a) (n a) (b a) := by
  unfold vB; fun_prop
@[fun_prop] theorem pt_cmdsB (c14 : ℕ) (hT : PT T) (hn : PT n) (hP : PT P) (hJ : PT J) (hh : PT h) (hb : PT b) :
    PT fun a => cmdsB c14 (T a) (n a) (P a) (J a) (h a) (b a) := by unfold cmdsB; fun_prop
@[fun_prop] theorem pt_outB (C0 c14 : ℕ) (hT : PT T) (hn : PT n) (hP : PT P) (hJ : PT J) (hh : PT h) (hb : PT b) :
    PT fun a => outB C0 c14 (T a) (n a) (P a) (J a) (h a) (b a) := by unfold outB; fun_prop
@[fun_prop] theorem pt_szB {G : α → List (List (ℕ ⊕ ℕ))} (hG : PT G) : PT fun a => szB (G a) := by unfold szB; fun_prop
@[fun_prop] theorem pt_minG {G : α → List (List (ℕ ⊕ ℕ))} {L : α → List (List (List (ℕ ⊕ ℕ)))} (hG : PT G) (hL : PT L) :
    PT fun a => minG (G a) (L a) := by
  unfold minG
  refine PT.foldl_add (g := fun _ (x : List (List (ℕ ⊕ ℕ))) s => cond (decide (szB x < szB s)) x s) hL hG
    (by fun_prop) ⟨fun a => esz (L a), hL.pb, fun a x hx s => ?_⟩
  have := esz_mem hx
  cases decide (szB x < szB s) <;> simp only [cond_true, cond_false] <;> omega
@[fun_prop] theorem pt_pP (cP : ℕ) (hn : PT n) : PT fun a => pP cP (n a) := by unfold pP; fun_prop
@[fun_prop] theorem pt_pJ (hn : PT n) : PT fun a => pJ (n a) := by unfold pJ; fun_prop
@[fun_prop] theorem pt_pM (cM : ℕ) (hn : PT n) : PT fun a => pM cM (n a) := by unfold pM; fun_prop
@[fun_prop] theorem pt_pW (cP cM : ℕ) (hn : PT n) : PT fun a => pW cP cM (n a) := by unfold pW; fun_prop
@[fun_prop] theorem pt_pH (cP cM cZ : ℕ) (hT : PT T) (hn : PT n) : PT fun a => pH cP cM cZ (T a) (n a) := by
  unfold pH; fun_prop

/-- the program runs in polynomial time -/
theorem pt_prog (C0 c14 cP cM cZ : ℕ) : PT fun T : List ℕ => prog C0 c14 cP cM cZ T := by unfold prog; fun_prop
end

end Grammar
