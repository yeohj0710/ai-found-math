import Attractor.CenterSide
import Attractor.Pot
import Attractor.Levels
open Finset Classical
noncomputable section
namespace Attractor.CC

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α]
variable {T : ℤ → α} {K n u m k i j : ℕ} {σ : Equiv.Perm (Key K α)}
variable {a b p t : ℤ} {d : Bool} {P : Finset ℤ} {μ : ℤ → ℝ}
set_option maxHeartbeats 1600000
variable {U L : List α} {l : ℕ}
variable {x : Cell α}

inductive Dir | fwd | mid | back deriving DecidableEq, Fintype
open Dir

def side : Dir → Bool | back => true | _ => false
def off : Dir → ℕ → ℤ | fwd => fun _ => 1 | _ => fun u => -(u:ℤ)
def spanD : Dir → ℕ → ℕ | mid => fun u => 2*u+1 | _ => id

variable {v : Dir}
def other (u m : ℕ) (a : ℤ) (d : Bool) := if d then a-m+4*u else a+4*u
structure Fit (u m : ℕ) (a p : ℤ) (v : Dir) (r : ℕ) : Prop where
  len : r ≤ m
  patchL : start u a (side v) r ≤ a-3*u
  patchR : a+3*u ≤ start u a (side v) r+r
  lo : start u a (side v) r ≤ p+off v u
  hi : p+off v u+spanD v u ≤ start u a (side v) r+r
  left : p+off v (128*u) ≤ start u a (side v) r
  right : start u a (side v) r+r ≤ p+off v (128*u)+spanD v (128*u)
  oppL : p+off v (128*u) ≤ other u m a (side v)
  oppR : other u m a (side v)+(m-8*u:ℕ) ≤ p+off v (128*u)+spanD v (128*u)

lemma fits (hu : 0 < u) (h : 24*u ≤ m) (h' : m ≤ 42*u)
    (ls : Bool → ℕ) (hl : ∀ d, 8*u < ls d) (hm : ∀ d, ls d ≤ m)
    (l : a+4*u-ls false ≤ p) (r : p < a-4*u+ls true) :
    ∃ v t, Fit u m a p v t ∧ t < ls (side v) := by
  have := hl false
  have := hl true
  have := hm false
  have := hm true
  by_cases e : p < a-3*u
  · refine ⟨fwd,(a+4*u-(p+1)).toNat,?_,?_⟩
    · constructor <;> (try simp [start,side,off,spanD,other]) <;> omega
    · simp only [side]; omega
  by_cases g : a+3*u ≤ p
  · refine ⟨back,(p-(a-4*u)).toNat,?_,?_⟩
    · constructor <;> (try simp [start,side,off,spanD,other]) <;> omega
    · simp only [side]; omega
  refine ⟨mid,8*u,?_,hl false⟩
  constructor <;> (try simp [start,side,off,spanD,other]) <;> omega

structure Wit (σ : Orders K α) (T : ℤ → α) (u m k : ℕ) (x : Cell α) (p : ℤ) where
  a : ℤ
  v : Dir
  r : ℕ
  cen : Cent σ T u a
  grp : core T u a = x.1
  loc : a ∈ win u (p-128*u)
  adj : ∀ d, block x d ∈ nbr (rank T u m x.1 d (ctx T u m a d) / k)
  fit : Fit u m a p v r
  wide : k ≤ (sublist T u m x.1 (side v) (seg T u a (side v) r)).card

lemma witness_mass (M : Marked n T P μ) (hu : 0 < u) (hK : 4*u ≤ K)
    (h : 24*u ≤ m) (h' : m ≤ 42*u) (hk : 0 < k) (hx : x ∈ crit σ T u m k) :
    1 ≤ ∑ p ∈ P.filter (fun p => Nonempty (Wit σ T u m k x p)), μ p := by
  have hm : 8*u ≤ m := by omega
  obtain ⟨a,hc,eg,hb⟩ := occ_pos hu hK hm hx
  choose ls hl lm hs hw using fun d => cut (T:=T) hm hk a d (by rw [eg]; exact (hb d).2)
  have := hl false
  have := hl true
  have := lm false
  have := lm true
  let A := a+4*u-ls false
  let B := a-4*u+ls true
  refine (M.cov A (B-A).toNat (by unfold A B; omega)).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => (M.pos p (mem_filter.mp hp).1).le))
  intro p hp
  obtain ⟨hp,c,ec,l,r⟩ := mem_filter.mp hp
  let s := c-A
  have e (z) (l : A ≤ z) (r : z < B) : T z = T (z+s) :=
    W_eq_iff_int.mp ec.symm z l (by omega)
  have H := Cent.congr σ hu hK (j:=a) (d:=s) (T':=T)
    (fun z l r => e z (by unfold A; omega) (by unfold B; omega)) hc
  have E (d) : seg T u a d (ls d) = seg T u (a+s) d (ls d) := by
    apply seg_move
    intro z l r
    apply e <;> cases d <;> simp [start,A,B] at l r ⊢ <;> omega
  have G : core T u (a+s) = core T u a := by
    unfold core
    symm
    apply W_eq_iff_int.mpr
    rw [show a+s-4*(u:ℤ)-(a-4*u) = s by ring]
    exact fun z l r => e z (by unfold A; omega) (by unfold B; omega)
  have bounds : a+s+4*u-ls false ≤ p ∧ p < a+s-4*u+ls true := by
    unfold s A; unfold B A at r; omega
  obtain ⟨v,t,fit,lt⟩ := fits hu h h' ls hl lm bounds.1 bounds.2
  refine mem_filter.mpr ⟨hp,⟨⟨a+s,v,t,H,G.trans eg,mem_Icc.mpr ⟨by omega,by omega⟩,?_,fit,?_⟩⟩⟩
  · intro d
    rw [(hb d).1,← eg]
    obtain ⟨lo,hi⟩ := interval T u m (core T u a) d (seg T u a d (ls d))
    have orig : ctx T u m a d ∈ sublist T u m (core T u a) d (seg T u a d (ls d)) :=
      mem_filter.mpr ⟨ctx_mem hm _ _ _,by rw [book_eq hm]; exact seg_pre _ _ _ _ (lm d)⟩
    have mov : ctx T u m (a+s) d ∈ sublist T u m (core T u a) d (seg T u a d (ls d)) := by
      rw [← G,E]
      exact mem_filter.mpr ⟨ctx_mem hm _ _ _,by rw [book_eq hm]; exact seg_pre _ _ _ _ (lm d)⟩
    obtain ⟨a1,a2⟩ := hi _ orig
    obtain ⟨b1,b2⟩ := hi _ mov
    have z := Nat.add_le_add_left (hs d) lo
    exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr (blocks_near hk b1 (b2.trans_le z) a1 (a2.trans_le z)),
      blocks_near hk a1 (a2.trans_le z) b1 (b2.trans_le z)⟩
  · rw [← eg,← shrink (E (side v)) lt.le]
    exact hw _ _ lt

def leaves (σ : Orders K α) (T : ℤ → α) (u m : ℕ) (d : Bool) :=
  (cores σ T u).biUnion fun U => (labs T u m U d).image fun L => (U,L)
lemma leafmem {z : List α × List α} :
    z ∈ leaves σ T u m d ↔ z.1 ∈ cores σ T u ∧ z.2 ∈ labs T u m z.1 d := by
  simp only [leaves,mem_biUnion,mem_image]
  constructor
  · rintro ⟨U,h,L,g,rfl⟩; exact ⟨h,g⟩
  · rintro ⟨h,g⟩; exact ⟨_,h,_,g,rfl⟩
def leaf (T : ℤ → α) (u m : ℕ) (d : Bool) (a : ℤ) := (core T u a,ctx T u m a d)
lemma leaf_mem (hm : 8*u ≤ m) (hc : Cent σ T u a) (d : Bool) :
    leaf T u m d a ∈ leaves σ T u m d :=
  leafmem.mpr ⟨mem_filter.mpr ⟨mem_allWords.mpr (by simp [leaf,core]),a,hc,rfl⟩,ctx_mem hm _ _ _⟩

abbrev X (σ : Orders K α) (T : ℤ → α) (u m : ℕ) (d : Bool) := ↥(leaves σ T u m d)
def grp (z : X σ T u m d) := z.val.1
def num (z : X σ T u m d) := rank T u m (grp z) d z.val.2
def node (σ : Orders K α) (T : ℤ → α) (u m : ℕ) (d : Bool) (s : List α) :=
  (univ : Finset (X σ T u m d)).filter fun z => s <+: book d z.val.1 z.val.2
lemma part_card (h : U ∈ cores σ T u) (m d) (s : List α) :
    (part grp (node σ T u m d s) U).card = (sublist T u m U d s).card := by
  refine card_bij (fun z _ => z.val.2) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hn,he⟩ := mem_filter.mp hz
    change z.val.1 = U at he
    subst U
    exact mem_filter.mpr ⟨(leafmem.mp z.2).2,(mem_filter.mp hn).2⟩
  · intro z hz w hw e
    exact Subtype.ext (Prod.ext (((mem_filter.mp hz).2 : grp z = U).trans (mem_filter.mp hw).2.symm) e)
  · intro L hL
    obtain ⟨hl,hp⟩ := mem_filter.mp hL
    exact ⟨⟨(U,L),leafmem.mpr ⟨h,hl⟩⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩,rfl⟩
lemma hint (σ : Orders K α) (T : ℤ → α) (u m d) (s U : List α) :
    ∃ lo, ∀ z ∈ part grp (node σ T u m d s) U,
      lo ≤ num z ∧ num z < lo + (part grp (node σ T u m d s) U).card := by
  obtain ⟨lo,h⟩ := interval T u m U d s
  refine ⟨lo,fun z hz => ?_⟩
  obtain ⟨hn,he⟩ := mem_filter.mp hz
  change z.val.1 = U at he
  subst U
  obtain ⟨hc,hl⟩ := leafmem.mp z.2
  rw [part_card hc]
  exact h _ (mem_filter.mpr ⟨hl,(mem_filter.mp hn).2⟩)
lemma laminar (σ : Orders K α) (T : ℤ → α) (u m d) (s t : List α) :
    node σ T u m d s ⊆ node σ T u m d t ∨ node σ T u m d t ⊆ node σ T u m d s ∨
    Disjoint (node σ T u m d s) (node σ T u m d t) := by
  by_cases h : Disjoint (node σ T u m d s) (node σ T u m d t)
  · exact .inr (.inr h)
  obtain ⟨z,hz,ht⟩ := not_disjoint_iff.mp h
  have a := (mem_filter.mp hz).2
  have b := (mem_filter.mp ht).2
  rcases le_total t.length s.length with e|e
  · exact .inl fun w hw => mem_filter.mpr ⟨mem_univ _,(List.prefix_of_prefix_length_le b a e).trans (mem_filter.mp hw).2⟩
  · exact .inr (.inl fun w hw => mem_filter.mpr ⟨mem_univ _,(List.prefix_of_prefix_length_le a b e).trans (mem_filter.mp hw).2⟩)
end Attractor.CC
