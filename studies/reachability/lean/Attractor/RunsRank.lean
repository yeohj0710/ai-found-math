import Attractor.RunsLabels
import Attractor.Witness
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}

abbrev Group (α : Type) := Set (ℤ → α)
def group (x : Lab α) := orb x.1
variable [LinearOrder α] {L : Finset (Lab α)} {x y z : Lab α} {j k : ℕ}
def same (x y : Lab α) (j : ℕ) := x.1 = y.1 ∧ ∀ i < j, x.2 i = y.2 i
def root (L : Finset (Lab α)) (x : Lab α) : Finset L :=
  univ.filter fun y => group y.val = group x
def node (L : Finset (Lab α)) (x : Lab α) (j : ℕ) : Finset L :=
  univ.filter fun y => same y.val x j
@[simp] lemma mem_root {t : L} : t ∈ root L x ↔ group t.val = group x := by simp [root]
@[simp] lemma mem_node {t : L} : t ∈ node L x j ↔ same t.val x j := by simp [node]

lemma same.chain (h : same x y j) (e : same z y k) (hk : k ≤ j) : same x z k :=
  ⟨h.1.trans e.1.symm,fun i hi => (h.2 i (by omega)).trans (e.2 i hi).symm⟩
lemma same.grp (h : same x y j) : group x = group y := congrArg orb h.1
lemma same.refl (x : Lab α) (j : ℕ) : same x x j := ⟨rfl,fun _ _ => rfl⟩

def TreeNode (A : Finset L) := (∃ x, A = root L x) ∨ ∃ x j, A = node L x j

lemma laminar {A B : Finset L} (ha : TreeNode A) (hb : TreeNode B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  by_cases h : Disjoint A B
  · exact .inr (.inr h)
  obtain ⟨w,wa,wb⟩ := not_disjoint_iff.mp h
  rcases ha with ⟨x,rfl⟩|⟨x,j,rfl⟩ <;> rcases hb with ⟨y,rfl⟩|⟨y,k,rfl⟩ <;>
    simp only [mem_root,mem_node] at wa wb
  · rw [show root L x = root L y by ext; simp [← wa,← wb]]
    exact .inl Subset.rfl
  · exact .inr (.inl fun z hz => mem_root.mpr ((mem_node.mp hz).grp.trans (wb.grp.symm.trans wa)))
  · exact .inl fun z hz => mem_root.mpr ((mem_node.mp hz).grp.trans (wa.grp.symm.trans wb))
  · rcases le_total k j with h|h
    · exact .inl fun z hz => mem_node.mpr (((mem_node.mp hz).chain wa le_rfl).chain
        ((same.refl _ _).chain wb le_rfl) h)
    · right; left
      intro z hz
      have wz := (mem_node.mp hz).chain wb le_rfl
      exact mem_node.mpr (wz.chain ((same.refl _ _).chain wa le_rfl) h)

structure Head (α : Type) where
  p : ℤ → α
local instance orderF : LinearOrder (Head α) := linearOrderOfSTO WellOrderingRel
def key (x : Lab α) := toLex (Head.mk x.1,toLex x.2)
def rk (L : Finset (Lab α)) (x : Lab α) :=
  ((root L x).filter fun t => key t.val < key x).card

lemma rk_small : rk L x ≤ (root L x).card := card_filter_le _ _
lemma rk_inj (hx : x ∈ L) (hy : y ∈ L) (e : group x = group y) (r : rk L x = rk L y) : x = y := by
  have lt {p q : Lab α} (hp : p ∈ L) (h : group p = group q) (v : key p < key q) :
      rk L p < rk L q := by
    apply card_lt_card
    refine ⟨fun z hz => ?_,fun sub => ?_⟩
    · obtain ⟨u,w⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_root.mpr ((mem_root.mp u).trans h),w.trans v⟩
    · have hh := sub ((mem_filter (a := (⟨p,hp⟩ : L))).mpr ⟨mem_root.mpr h,v⟩)
      exact lt_irrefl _ (mem_filter.mp hh).2
  rcases lt_trichotomy (key x) (key y) with h|h|h
  · exact absurd r (lt hx e h).ne
  · exact Prod.ext (congrArg (fun a : Lex (Head α × Lex (ℕ → Lex (Bool × α))) => (ofLex a).1.p) h)
      (congrArg (fun a : Lex (Head α × Lex (ℕ → Lex (Bool × α))) => ofLex ((ofLex a).2)) h)
  · exact absurd r.symm (lt hy e.symm h).ne

lemma key_between (h : same x z j) (a : key x < key y) (b : key y < key z) : same y z j := by
  simp only [key,Prod.Lex.toLex_lt_toLex] at a b
  have eq : Head.mk x.1 = Head.mk z.1 := congrArg Head.mk h.1
  have e : Head.mk y.1 = Head.mk z.1 := le_antisymm (b.elim le_of_lt (fun v => v.1.le))
    (eq ▸ a.elim le_of_lt (fun v => v.1.le))
  refine ⟨congrArg Head.p e,?_⟩
  obtain ⟨i,hi,li⟩ := (a.resolve_left (by rw [eq,e]; exact lt_irrefl _)).2
  obtain ⟨k,hk,lk⟩ := (b.resolve_left (by rw [e]; exact lt_irrefl _)).2
  intro r hr
  apply hk
  by_contra hn
  have kj : k < j := by omega
  rcases lt_trichotomy i k with l|l|l
  · have eq := (h.2 i (by omega)).trans (hk i l).symm
    exact li.ne eq
  · subst i
    exact (lt_trans li lk).ne (h.2 k kj)
  · exact lk.ne ((hi k l).symm.trans (h.2 k kj))

private lemma width {β γ : Type} [LinearOrder γ] (A B : Finset β) (v : β → γ)
    (w z : β) (hz : z ∈ A) (hm : v w ≤ v z)
    (cv : ∀ y ∈ B, v w ≤ v y → v y < v z → y ∈ A) :
    ((B.filter fun y => v y < v w).card ≤ (B.filter fun y => v y < v z).card) ∧
    (B.filter fun y => v y < v z).card < (B.filter fun y => v y < v w).card + A.card := by
  constructor
  · exact card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
      (mem_filter.mp hy).2.trans_le hm⟩
  · apply lt_of_lt_of_le _ (card_union_le _ _)
    apply card_lt_card
    constructor
    · intro y hy
      obtain ⟨h,l⟩ := mem_filter.mp hy
      rcases lt_or_ge (v y) (v w) with u|u
      · exact mem_union_left _ (mem_filter.mpr ⟨h,u⟩)
      · exact mem_union_right _ (cv y h u l)
    · intro sub
      exact lt_irrefl _ (mem_filter.mp (sub (mem_union_right _ hz))).2

lemma interval {A : Finset L} (ha : TreeNode A) :
    ∃ lo, ∀ x ∈ A, lo ≤ rk L x.val ∧ rk L x.val < lo + A.card := by
  rcases A.eq_empty_or_nonempty with h|h
  · subst A; simp
  obtain ⟨w,hw,hm⟩ := A.exists_min_image (fun x => key x.val) h
  have cv : ∀ z ∈ A, group w.val = group z.val ∧
      ∀ y : L, group y.val = group z.val → key w.val ≤ key y.val → key y.val < key z.val → y ∈ A := by
    rcases ha with ⟨x,rfl⟩|⟨x,j,rfl⟩
    · exact fun z hz => ⟨(mem_root.mp hw).trans (mem_root.mp hz).symm,
        fun y e _ _ => mem_root.mpr (e.trans (mem_root.mp hz))⟩
    · intro z hz
      have p := mem_node.mp hw
      have q := mem_node.mp hz
      refine ⟨p.grp.trans q.grp.symm,fun y _ l r => mem_node.mpr ?_⟩
      rcases l.eq_or_lt with l|l
      · have eq : w.val = y.val := Prod.ext (congrArg (fun a : Lex (Head α × Lex (ℕ → Lex (Bool × α))) => (ofLex a).1.p) l)
          (congrArg (fun a : Lex (Head α × Lex (ℕ → Lex (Bool × α))) => ofLex ((ofLex a).2)) l)
        rwa [← eq]
      · have v := key_between (p.chain q le_rfl) l r
        exact v.chain ((same.refl _ _).chain q le_rfl) le_rfl
  refine ⟨rk L w.val,fun z hz => ?_⟩
  have eq : root L w.val = root L z.val := by ext; simp [(cv z hz).1]
  unfold rk
  rw [eq]
  exact width A (root L z.val) (fun x => key x.val) w z hz (hm z hz)
    (fun y hy => (cv z hz).2 y (mem_root.mp hy))

end Attractor.RC
