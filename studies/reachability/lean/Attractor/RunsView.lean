import Attractor.RunsWitness
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}
variable [Zero α] [LinearOrder α] [Fintype α]
variable {k j : ℕ} {p : ℤ} {x : Cell α}

def off (d : Bool) (u : ℕ) : ℤ := if d then -u else 1
def V (T : ℤ → α) (d : Bool) (u : ℕ) (p J : ℤ) :=
  InW T (off d u) u (64*u) p J
def Wit.A (w : Wit T u k x p) (d : Bool) :=
  let l := depth d w.a w.b p
  let y := label T u w.a w.b w.f d
  if l = 0 then root (leaves T u) y else node (leaves T u) y l

def Wit.good (w : Wit T u k x p) (d : Bool) :=
  (if d then w.a+4*u ≤ p else p+4*u < w.b) ∧
  (depth d w.a w.b p = 0 → qblock x = 0)
def Wit.special (w : Wit T u k x p) := w.a-1 ≤ p ∧ p ≤ w.b ∧ qblock x ≠ 0

lemma Wit.split (w : Wit T u k x p) :
    w.good false ∨ w.good true ∨ w.special := by
  have := w.med.lo
  simp [good,special,depth,pt,idx]
  omega

lemma Wit.tree (w : Wit T u k x p) (d : Bool) : TreeNode (w.A d) := by
  unfold A
  dsimp only
  split
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,_,rfl⟩
lemma Wit.part (w : Wit T u k x p) (d : Bool) {z : leaves T u} (hz : z ∈ w.A d) :
    group z.val = x.1 := by
  simp only [A] at hz
  split at hz
  · exact (mem_root.mp hz).trans (label_group.trans w.grp)
  · exact (mem_node.mp hz).grp.trans (label_group.trans w.grp)

lemma Wit.member (w : Wit T u k x p) (d : Bool) :
    (⟨_,w.med.leaf d⟩ : leaves T u) ∈ w.A d := by
  simp only [A]
  split
  · exact mem_root.mpr rfl
  · exact mem_node.mpr (same.refl _ _)

lemma Wit.width (w : Wit T u k x p) (h : w.good d) : k ≤ (w.A d).card := by
  simp only [A]
  split
  · exact w.big (h.2 ‹_›) d
  · exact w.wide d (by omega)

lemma leaf_occ (z : leaves T u) :
    ∃ d s f, Edge T u d s f ∧ z.val = lab T u d s f := by
  rcases mem_union.mp z.2 with h|h
  · exact ⟨false,mem_labs.mp h⟩
  · exact ⟨true,mem_labs.mp h⟩

lemma small_inside (E : Edge T u d s g) (e : orb g = orb f)
    (H : Matches T f a b) (ha : a ≤ c) (hb : c+u ≤ b) :
    InW T 0 u (64*u) c (s-8*u) := by
  have hf : f ∈ orb g := by rw [e]; exact ⟨0,by ext; simp [sh]⟩
  obtain ⟨v,rfl⟩ := hf
  let z := if d then s-4*u else s
  let r := z+(v+c-z)%(per g:ℤ)
  have hr : z ≤ r ∧ r < z+u := by
    have hp : 0 < (per g:ℤ) := by exact_mod_cast E.pat.pos
    have := Int.emod_nonneg (v+c-z) hp.ne'
    have := Int.emod_lt_of_pos (v+c-z) hp
    have := E.pat.le
    unfold r; omega
  refine ⟨r,by cases d <;> simp [z] at hr <;> omega,
    by cases d <;> simp [z] at hr <;> omega,fun i hi => ?_⟩
  have ok := E.ok (idx d s (r+i)) (by cases d <;> simp [idx,z] at hr ⊢ <;> omega)
    (by cases d <;> simp [idx,z] at hr ⊢ <;> omega)
  rw [show loc d s (idx d s (r+i)) = r+i by cases d <;> simp [loc,idx]] at ok
  rw [ok,add_zero,H _ (by omega) (by omega)]
  have hg : Function.Periodic (fun x => g (x+i)) (per g:ℤ) :=
    fun x => by simpa [add_right_comm] using E.pat.rep (x+i)
  simpa [r,sh,add_assoc] using (periodic_reduce hg z (v+c)).symm

lemma small_out (E : Edge T u d s g) (w : Wit T u k x p) (h : w.good d)
    (hd : 0 < depth d w.a w.b p)
    (hs : same (lab T u d s g) (label T u w.a w.b w.f d) (depth d w.a w.b p)) :
    V T d u p (s-8*u) := by
  let b := pt d w.a w.b
  have lo := w.low
  have hi := w.high
  let c := p+off d u
  have hh (i : ℕ) (hl : i < u) :
      -(8*(u:ℤ)) ≤ idx d b (c+i) ∧ idx d b (c+i) < 4*(u:ℤ) ∧
      -↑(depth d w.a w.b p) ≤ idx d b (c+i) := by
    cases d <;> simp [b,c,idx,pt,depth,off] at hd ⊢ <;> omega
  refine ⟨c+(s-b),by cases d <;> simp [c,b,pt,depth,off,idx] at hd ⊢ <;> omega,
    by cases d <;> simp [c,b,pt,depth,off,idx] at hd ⊢ <;> omega,fun i hi => ?_⟩
  let l := idx d b (c+i)
  have eq : loc d b l = c+i := by cases d <;> simp [l,loc,idx]
  have eq' : loc d s l = c+(s-b)+i := by cases d <;> simp [l,loc,idx] <;> ring
  change T (c+(s-b)+i) = T (c+i)
  rw [← eq',← eq]
  obtain ⟨l0,l1,l2⟩ := hh i hi
  change -(8*(u:ℤ)) ≤ l at l0
  change -↑(depth d w.a w.b p) ≤ l at l2
  by_cases hl : 0 ≤ l
  · have r := (w.med.edge d).ok l hl l1
    rw [E.ok _ hl l1,r]
    have he := congrFun hs.1 (loc d b l-b)
    change g (s+(loc d b l-b)) = w.f (b+(loc d b l-b)) at he
    rwa [show s+(loc d b l-b) = loc d s l by cases d <;> simp [loc] <;> ring,
      show b+(loc d b l-b) = loc d b l by ring] at he
  · have he := hs.2 (-1-l).toNat (by omega)
    have he' := congrArg (fun x : Lex (Bool × α) => (ofLex x).2) he
    simp only [label,lab,if_pos (show (-1-l).toNat < 8*u by omega),show -1-↑(-1-l).toNat = l by omega] at he'
    exact he'

lemma leaf_window (z : leaves T u) :
    ∃ J, ∀ {x p k d} (w : Wit T u k x p), w.good d → z ∈ w.A d → V T d u p J := by
  obtain ⟨d,s,g,E,e⟩ := leaf_occ z
  refine ⟨s-8*u,?_⟩
  intro x p k d' w h hz
  have eg := w.part d' hz
  rw [e,show group (lab T u d s g) = orb g from orb_sh _ _,← w.grp] at eg
  simp only [Wit.A] at hz
  split at hz
  · rename_i eq
    have l := h.1
    have h' := small_inside (c:=p+off d' u) E eg w.med.ok
      (by cases d' <;> simp [off,depth,idx,pt] at l eq ⊢ <;> omega)
      (by cases d' <;> simp [off,depth,idx,pt] at l eq ⊢ <;> omega)
    simpa [V,InW] using h'
  · rename_i ne
    have hs := mem_node.mp hz
    rw [e] at hs
    have ed : d = d' := congrArg (fun v : Lex (Bool × α) => (ofLex v).1) (hs.2 0 (by omega))
    subst d'
    exact small_out E w h (by omega) hs

end Attractor.RC
