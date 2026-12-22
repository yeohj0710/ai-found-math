import Attractor.Pot
import Attractor.Runs
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}

def sh (f : ℤ → α) (s : ℤ) := fun i => f (s+i)
def orb (f : ℤ → α) : Set (ℤ → α) := Set.range (sh f)
lemma orb_sh (f : ℤ → α) (s : ℤ) : orb (sh f s) = orb f := by
  ext g
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨s+t, by ext i; simp [sh,add_assoc]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t-s, by ext i; simp [sh,← add_assoc]⟩

def per (f : ℤ → α) := sInf {v : ℕ | 0 < v ∧ Function.Periodic f (v:ℤ)}
structure Pat (u : ℕ) (f : ℤ → α) : Prop where
  pos : 0 < per f
  le : per f ≤ u
  rep : Function.Periodic f (per f : ℤ)

lemma mkPat {v : ℤ} (hv : 0 < v) (hle : v ≤ u) (h : Function.Periodic f v) : Pat u f := by
  have hh : v.toNat ∈ {k : ℕ | 0 < k ∧ Function.Periodic f (k:ℤ)} :=
    ⟨by omega, by simpa [Int.toNat_of_nonneg hv.le]⟩
  have h' := Nat.sInf_mem (Set.nonempty_of_mem hh)
  exact ⟨h'.1,(Nat.sInf_le hh).trans (by omega),h'.2⟩

@[simp] lemma per_sh (f : ℤ → α) (s : ℤ) : per (sh f s) = per f := by
  unfold per
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
  · simpa [sh,← add_assoc] using h (i-s)
  · simpa [sh,← add_assoc] using h (s+i)

lemma Pat.shift (h : Pat u f) (s : ℤ) : Pat u (sh f s) := by
  constructor <;> rw [per_sh]
  · exact h.pos
  · exact h.le
  · intro i
    simpa [sh,← add_assoc] using h.rep (s+i)

lemma Pat.uniq (h : Pat u f) (l : Pat u g) (a : ℤ)
    (e : ∀ x, a ≤ x → x < a + 2*u → f x = g x) : f = g := by
  have := h.le
  have := l.le
  exact overlap_rule (by exact_mod_cast h.pos) (by exact_mod_cast l.pos) h.rep l.rep a
    (fun x hx hy => e x hx (by omega))

def loc (d : Bool) (s i : ℤ) := if d then s-1-i else s+i
def pt (d : Bool) (a b : ℤ) := if d then b else a
def idx (d : Bool) (s p : ℤ) := if d then s-1-p else p-s
def farEnd (d : Bool) (s r : ℤ) := if d then s-r else s+r
def Matches (T f : ℤ → α) (a b : ℤ) := ∀ x, a ≤ x → x < b → T x = f x
structure Edge (T : ℤ → α) (u : ℕ) (d : Bool) (s : ℤ) (f : ℤ → α) : Prop where
  pat : Pat u f
  mis : T (loc d s (-1)) ≠ f (loc d s (-1))
  ok : ∀ i, 0 ≤ i → i < 4*(u:ℤ) → T (loc d s i) = f (loc d s i)

structure Med (T : ℤ → α) (u : ℕ) (a b : ℤ) (f : ℤ → α) : Prop where
  pat : Pat u f
  lo : a + 8*u ≤ b
  hi : b < a + 64*u
  left : T (a-1) ≠ f (a-1)
  right : T b ≠ f b
  ok : Matches T f a b

def Long (T : ℤ → α) (u : ℕ) (d : Bool) (s : ℤ) (f : ℤ → α) :=
  Edge T u d s f ∧ ∀ i, 0 ≤ i → i < 64*(u:ℤ) → T (loc d s i) = f (loc d s i)

lemma Med.edge (h : Med T u a b f) (d : Bool) : Edge T u d (pt d a b) f := by
  have := h.lo
  cases d <;> simp [pt] <;> refine ⟨h.pat, ?_, fun i hi hj => h.ok _ ?_ ?_⟩ <;>
    simp [loc] <;> first | exact h.left | exact h.right | omega

lemma Med.run (h : Med T u a b f) : IsRun T u a b f (per f) :=
  ⟨by exact_mod_cast h.pat.pos,by exact_mod_cast h.pat.le,by have := h.lo; omega,
   h.pat.rep,h.ok,h.left,h.right⟩

lemma Edge.close (h : Edge T u d s f) (l : Edge T u d t g)
    (e : s ≤ t + u) (e' : t ≤ s + u) : s = t ∧ f = g := by
  have p : f = g := by
    apply h.pat.uniq l.pat (if d then s-3*u else s+u)
    intro x hx hy
    have E (z : ℤ) (hz : z ≤ s + u) (hz' : s ≤ z + u) (F : ℤ → α)
        (w : Edge T u d z F) : T x = F x := by
      have eq : loc d z (idx d z x) = x := by cases d <;> simp [loc,idx]
      rw [← eq]
      apply w.ok <;> cases d <;> simp [idx] at * <;> omega
    exact (E s (by omega) (by omega) f h).symm.trans (E t e' e g l)
  subst g
  refine ⟨?_,rfl⟩
  by_contra ne
  have aux {x y : ℤ} (w : Edge T u d x f) (v : Edge T u d y f)
      (hh : 0 ≤ idx d x (loc d y (-1))) (hh' : idx d x (loc d y (-1)) < 4*(u:ℤ)) : False := by
    apply v.mis
    simpa [show loc d x (idx d x (loc d y (-1))) = loc d y (-1) by
      cases d <;> simp [loc,idx]] using w.ok _ hh hh'
  rcases lt_or_gt_of_ne ne with hst|hst <;> cases d
  · apply aux h l <;> simp [idx,loc] <;> omega
  · apply aux l h <;> simp [idx,loc] <;> omega
  · apply aux l h <;> simp [idx,loc] <;> omega
  · apply aux h l <;> simp [idx,loc] <;> omega

abbrev Lab (α : Type) := (ℤ → α) × (ℕ → Lex (Bool × α))
variable [Zero α]
def lab (T : ℤ → α) (u : ℕ) (d : Bool) (s : ℤ) (f : ℤ → α) : Lab α :=
  (sh f s,fun j => toLex (d, if j < 8*u then T (loc d s (-1-j)) else 0))

def Copy (T U : ℤ → α) (a b t : ℤ) := ∀ x, a ≤ x → x < b → U (x+t) = T x

lemma copyW (h : W U c m = W T a m) : Copy T U a (a+m) (c-a) := by
  intro x hx hy
  have e := List.map_inj_left.mp h (x-a).toNat (List.mem_range.mpr (by omega))
  change U (c+↑(x-a).toNat) = T (a+↑(x-a).toNat) at e
  rwa [show x+(c-a) = c+↑(x-a).toNat by omega,show T x = T (a+↑(x-a).toNat) by congr 1; omega]

lemma Copy.word (h : Copy T U a b t) (ha : a ≤ c) (hb : c+m ≤ b) : W T c m ∈ S U m := by
  refine ⟨c+t,List.map_inj_left.mpr fun j hj => ?_⟩
  have := List.mem_range.mp hj
  change U (c+t+j) = T (c+j)
  rw [add_right_comm]
  exact h _ (by omega) (by omega)

@[simp] lemma loc_add (d : Bool) (s i t : ℤ) : loc d (s+t) i = loc d s i + t := by
  cases d <;> simp [loc] <;> ring

lemma Edge.move (h : Edge T u d s f)
    (e : ∀ i, -1 ≤ i → i < 4*(u:ℤ) → U (loc d s i+t) = T (loc d s i)) :
    Edge U u d (s+t) (sh f (-t)) := by
  refine ⟨h.pat.shift _,?_,fun i hi hj => ?_⟩
  · simpa [sh,e _ le_rfl (by omega)] using h.mis
  · simp [sh,e i (by omega) hj,h.ok i hi hj]

lemma lab_move (e : ∀ i, -(8*(u:ℤ)) ≤ i → i < 0 → U (loc d s i+t) = T (loc d s i)) :
    lab U u d (s+t) (sh f (-t)) = lab T u d s f := by
  apply Prod.ext <;> funext j
  · simp [lab,sh]; congr 1; ring
  · simp only [lab,loc_add]
    split
    · rw [e _ (by omega) (by omega)]
    · rfl

end Attractor.RC
