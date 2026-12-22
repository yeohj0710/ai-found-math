import Attractor.RunsCode
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}

variable [Zero α] [LinearOrder α] [Fintype α]
variable {k j : ℕ} {p : ℤ} {x : Cell α}

def block (x : Cell α) (d : Bool) := if d then x.2.2.1 else x.2.1
def qblock (x : Cell α) := x.2.2.2
def near (x y : ℕ) := x ≤ y+1 ∧ y ≤ x+1
def depth (d : Bool) (a b p : ℤ) := (-(idx d (pt d a b) p)-1).toNat

structure Wit (T : ℤ → α) (u k : ℕ) (x : Cell α) (p : ℤ) where
  a : ℤ
  b : ℤ
  f : ℤ → α
  med : Med T u a b f
  grp : orb f = x.1
  quo : qval a b f / k = qblock x
  low : a-8*u ≤ p
  high : p < b+8*u
  adj : ∀ d, near (block x d) (rk (leaves T u) (label T u a b f d) / k)
  big : qblock x = 0 → ∀ d, k ≤ (root (leaves T u) (label T u a b f d)).card
  wide : ∀ d, 0 < depth d a b p →
    k ≤ (node (leaves T u) (label T u a b f d) (depth d a b p)).card

lemma cut (h : Med T u a b f) (d : Bool) (hk : 0 < k) :
    ∃ l, 0 < l ∧ l ≤ 8*u ∧
      (node (leaves T u) (label T u a b f d) l).card ≤ k ∧
      ∀ i, 0 < i → i < l → k ≤ (node (leaves T u) (label T u a b f d) i).card := by
  let L := leaves T u
  let y := label T u a b f d
  have one : (node L y (8*u)).card ≤ 1 := by
    have unique (z : L) (hz : z ∈ node L y (8*u)) : z.val = y := by
      have e := mem_node.mp hz
      refine Prod.ext e.1 (funext fun i => ?_)
      by_cases hi : i < 8*u
      · exact e.2 i hi
      have eq := e.2 0 (by have := h.pat.pos; have := h.pat.le; omega)
      have hh : ∃ d', z.val ∈ labs T u d' := (mem_union.mp z.2).elim
        (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)
      obtain ⟨d',l⟩ := hh
      obtain ⟨s,g,r,eg⟩ := mem_labs.mp l
      have ed : d' = d := by
        rw [eg] at eq
        exact congrArg (fun v : Lex (Bool × α) => (ofLex v).1) eq
      rw [eg,ed]; simp [lab,y,label,hi]
    exact card_le_one.mpr fun z hz w hw => Subtype.ext ((unique z hz).trans (unique w hw).symm)
  let R (i : ℕ) := 0 < i ∧ (node L y i).card ≤ k
  have ex : ∃ i, R i := ⟨8*u,by have := h.pat.pos; have := h.pat.le; omega,one.trans hk⟩
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,Nat.find_min' ex ⟨by have := h.pat.pos; have := h.pat.le; omega,
    one.trans hk⟩,(Nat.find_spec ex).2,fun i hi hl =>
      le_of_not_gt fun lt => Nat.find_min ex hl ⟨hi,lt.le⟩⟩

lemma Med.move (h : Med T u a b f) (e : Copy T T (a-1) (b+1) t) :
    Med T u (a+t) (b+t) (sh f (-t)) := by
  have := h.lo
  have := h.hi
  refine ⟨h.pat.shift _,by omega,by omega,?_,?_,fun x l r => ?_⟩
  · rw [show a+t-1 = a-1+t by ring,e _ le_rfl (by omega)]
    simpa [sh] using h.left
  · rw [e _ (by omega) (by omega)]
    simpa [sh] using h.right
  · simpa [sh,show -t+x = x-t by ring] using
      (e (x-t) (by omega) (by omega)).trans (h.ok _ (by omega) (by omega))

lemma moved_prefix {l : ℕ} (e : ∀ i : ℕ, i < l →
    T (loc d (pt d a b) (-1-i)+t) = T (loc d (pt d a b) (-1-i))) :
    same (label T u (a+t) (b+t) (sh f (-t)) d) (label T u a b f d) l := by
  have eq : pt d (a+t) (b+t) = pt d a b+t := by cases d <;> rfl
  constructor
  · funext i; simp [label,lab,eq,sh]; congr 1; ring
  · intro i hi
    simp [label,lab,eq,e i hi]

lemma witness_mass {P : Finset ℤ} {μ : ℤ → ℝ} (M : Marked n T P μ)
    (hx : x ∈ occupied T u j) :
    1 ≤ ∑ p ∈ P.filter (fun p => Nonempty (Wit T u (2^j) x p)), μ p := by
  obtain ⟨ne,a,b,f,h,grp,eq⟩ := occ_mem hx
  let L := leaves T u
  let k := 2^j
  have hk : 0 < k := by unfold k; positivity
  have lo := h.lo
  choose l hl hu hs hw using fun d => cut h d hk
  have l0 := hl false
  have l1 := hl true
  have u0 := hu false
  have u1 := hu true
  have r (d : Bool) : block x d = rk L (label T u a b f d) / k := by
    unfold block; rw [← eq]; cases d <;> rfl
  have q : qblock x = qval a b f / k := by unfold qblock; rw [← eq]; rfl
  let A := a-l false
  let B := b+l true
  refine (M.cov A (B-A).toNat (by unfold A B; omega)).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => (M.pos p (mem_filter.mp hp).1).le))
  intro p hp
  obtain ⟨hp,c,ec,hp1,hp2⟩ := mem_filter.mp hp
  let t := c-A
  have e : Copy T T A B t := fun z hz hz' => copyW ec z hz (by omega)
  have H := h.move (t:=t) (fun z hz hz' => e z (by unfold A; omega) (by unfold B; omega))
  let y := label T u a b f
  let z := label T u (a+t) (b+t) (sh f (-t))
  have vz (d : Bool) : same (z d) (y d) (l d) := by
    apply moved_prefix
    intro i hi
    apply e <;> cases d <;> simp [loc,pt,A,B] at * <;> omega
  have bounds : A+t ≤ p ∧ p < B+t := by unfold t; omega
  unfold A B at bounds
  refine mem_filter.mpr ⟨hp,⟨⟨a+t,b+t,_,H,by rw [orb_sh,grp],?_,by omega,by omega,?_,?_,?_⟩⟩⟩
  · rw [q]; simp [qval,k]
  · intro d
    rw [r]
    obtain ⟨v,hv⟩ := interval (L:=L) (A:=node L (y d) (l d)) (.inr ⟨_,_,rfl⟩)
    obtain ⟨a1,a2⟩ := hv ⟨_,h.leaf d⟩ (mem_node.mpr (same.refl _ _))
    obtain ⟨b1,b2⟩ := hv ⟨_,H.leaf d⟩ (mem_node.mpr (vz d))
    have m := Nat.add_le_add_left (hs d) v
    exact ⟨blocks_near hk a1 (a2.trans_le m) b1 (b2.trans_le m),
      blocks_near hk b1 (b2.trans_le m) a1 (a2.trans_le m)⟩
  · intro hq d
    have nz : block x false ≠ 0 ∨ block x true ≠ 0 := by
      by_contra! hn
      exact ne (Prod.ext hn.1 (Prod.ext hn.2 hq))
    obtain ⟨w,hn⟩ : ∃ w, block x w ≠ 0 := nz.elim (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
    rw [r] at hn
    have E : root L (label T u (a+t) (b+t) (sh f (-t)) d) = root L (y w) := by
      ext; simp [y,orb_sh]
    rw [E]
    exact (le_of_not_gt fun lt => hn (Nat.div_eq_of_lt lt)).trans rk_small
  · intro d hd
    let i := depth d (a+t) (b+t) p
    have hi : i < l d := by cases d <;> simp [i,depth,idx,pt] <;> omega
    apply (hw d i hd hi).trans
    apply card_le_card
    intro w hmem
    obtain ⟨he,hc⟩ := mem_node.mp hmem
    exact mem_node.mpr ⟨he.trans (vz d).1.symm,fun r hr =>
      (hc r hr).trans ((vz d).2 r (hr.trans hi)).symm⟩

end Attractor.RC
