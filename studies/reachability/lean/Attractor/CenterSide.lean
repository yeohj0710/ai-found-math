import Attractor.Density
import Attractor.CellsCount
import Attractor.Order
import Attractor.Witness
import Attractor.OneLevel
open Finset Classical
noncomputable section
namespace Attractor.CC

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α]
variable {T : ℤ → α} {K n u m k i j : ℕ} {σ : Equiv.Perm (Key K α)}
variable {a b p t : ℤ} {d : Bool} {P : Finset ℤ} {μ : ℤ → ℝ}
set_option maxHeartbeats 1600000
variable {U L : List α} {l : ℕ}

def core (T : ℤ → α) (u : ℕ) (a : ℤ) := W T (a-4*u) (8*u)
def ctx (T : ℤ → α) (u m : ℕ) (a : ℤ) (d : Bool) :=
  if d then W T (a+4*u) (m-8*u) else W T (a-m+4*u) (m-8*u)
def labs (T : ℤ → α) (u m : ℕ) (U : List α) (d : Bool) :=
  if d then RR T u m U else LL T u m U
def orient (d : Bool) (L : List α) := if d then L else L.reverse
def book (d : Bool) (U L : List α) := orient d U ++ orient d L
def start (u : ℕ) (a : ℤ) (d : Bool) (l : ℕ) := if d then a-4*u else a+4*u-l
def seg (T : ℤ → α) (u : ℕ) (a : ℤ) (d : Bool) (l : ℕ) :=
  orient d (W T (start u a d l) l)
lemma ctx_mem (hm : 8*u ≤ m) (T : ℤ → α) (a : ℤ) (d : Bool) :
    ctx T u m a d ∈ labs T u m (core T u a) d := by
  have h := mem_product.mp (mem_filter.mp (rel_mem (T:=T) hm a)).1
  cases d
  · exact h.1
  · exact h.2
lemma realize (hm : 8*u ≤ m) (hU : U.length = 8*u) (h : L ∈ labs T u m U d) :
    ∃ a, core T u a = U ∧ ctx T u m a d = L := by
  cases d
  · obtain ⟨b,rfl,rfl⟩ := (mem_LL hm hU).mp h
    exact ⟨b+m-4*u,by unfold core; congr 1; omega, by simp [ctx]; congr 1; omega⟩
  · obtain ⟨b,rfl,rfl⟩ := (mem_RR hm hU).mp h
    exact ⟨b+4*u,by simp [core], by simp [ctx]; congr 1; omega⟩
lemma book_eq (hm : 8*u ≤ m) (T : ℤ → α) (a : ℤ) (d : Bool) :
    book d (core T u a) (ctx T u m a d) = seg T u a d m := by
  cases d
  · simp only [book,orient,ctx,core,seg,start,Bool.false_eq_true,↓reduceIte]
    rw [← List.reverse_append,show a-4*(u:ℤ) = a-m+4*u+((m-8*u:ℕ):ℤ) by omega,← W_add]
    congr 2 <;> omega
  · simp only [book,orient,ctx,core,seg,start,↓reduceIte]
    rw [show a+4*(u:ℤ) = a-4*u+((8*u:ℕ):ℤ) by omega,← W_add]
    congr 1; omega
lemma seg_len (T : ℤ → α) (u a d l) : (seg T u a d l).length = l := by
  cases d <;> simp [seg,orient]
lemma seg_pre (T : ℤ → α) (u a d) (hl : l ≤ m) :
    seg T u a d l <+: seg T u a d m := by
  cases d
  · simp only [seg,orient,start,Bool.false_eq_true,↓reduceIte,List.reverse_prefix]
    convert W_suffix T (a+4*u-m) hl using 2
    congr 1; omega
  · simp only [seg,orient,start,↓reduceIte]
    refine ⟨W T (a-4*u+l) (m-l),?_⟩
    rw [← W_add,Nat.add_sub_of_le hl]
lemma seg_eq (h : seg T u a d l = seg T u b d l) :
    W T (start u a d l) l = W T (start u b d l) l := by
  cases d
  · exact List.reverse_injective h
  · exact h
lemma seg_move (s : ℤ) (h : ∀ x, start u a d l ≤ x → x < start u a d l+l → T x = T (x+s)) :
    seg T u a d l = seg T u (a+s) d l := by
  apply congrArg (orient d)
  apply W_eq_iff_int.mpr
  rw [show start u (a+s) d l - start u a d l = s by cases d <;> simp [start] <;> ring]
  exact h
lemma pre_eq {x y z : List α} (h : x <+: z) (g : y <+: z) (l : x.length = y.length) : x = y :=
  (List.prefix_of_prefix_length_le h g l.le).eq_of_length l
lemma shrink (h : seg T u a d l = seg T u b d l) {r : ℕ} (hr : r ≤ l) :
    seg T u a d r = seg T u b d r :=
  pre_eq (by rw [← h]; exact seg_pre T u a d hr : seg T u a d r <+: seg T u b d l) (seg_pre T u b d hr) (by rw [seg_len,seg_len])
def sublist (T : ℤ → α) (u m : ℕ) (U : List α) (d : Bool) (s : List α) :=
  (labs T u m U d).filter fun L => s <+: book d U L
def rank (T : ℤ → α) (u m : ℕ) (U : List α) (d : Bool) := rk (orient d) (labs T u m U d)
lemma interval (T : ℤ → α) (u m : ℕ) (U : List α) (d : Bool) (s : List α) :
    ∃ lo, ∀ L ∈ sublist T u m U d s,
      lo ≤ rank T u m U d L ∧ rank T u m U d L < lo + (sublist T u m U d s).card := by
  refine rk_interval (f:=orient d) (by cases d; exact List.reverse_injective; exact Function.injective_id)
    _ (fun L => s <+: book d U L) ?_
  intro A _ B _ C _ h g ab bc
  have mono (w : List α) {x y : List α} (e : x ≤ y) : w ++ x ≤ w ++ y := by
    induction w with
    | nil => exact e
    | cons a w ih =>
      rcases ih.eq_or_lt with eq|lt
      · simp [eq]
      · exact le_of_lt (List.Lex.cons lt)
  exact prefix_convex _ _ _ _ h g (mono _ ab) (mono _ bc)
lemma cut (hm : 8*u ≤ m) (hk : 0 < k) (a : ℤ) (d : Bool)
    (big : k < (labs T u m (core T u a) d).card) :
    ∃ l, 8*u < l ∧ l ≤ m ∧ (sublist T u m (core T u a) d (seg T u a d l)).card ≤ k ∧
      ∀ r < l, k ≤ (sublist T u m (core T u a) d (seg T u a d r)).card := by
  let R (l) := (sublist T u m (core T u a) d (seg T u a d l)).card ≤ k
  have last : R m := by
    apply le_trans _ hk
    have uniq (L) (h : L ∈ sublist T u m (core T u a) d (seg T u a d m)) :
        L = ctx T u m a d := by
      obtain ⟨hl,hp⟩ := mem_filter.mp h
      obtain ⟨b,e,f⟩ := realize hm (by simp [core]) hl
      have len : (book d (core T u a) L).length = m := by
        rw [← e,← f,book_eq hm,seg_len]
      have eq := hp.eq_of_length ((seg_len ..).trans len.symm)
      rw [← book_eq hm] at eq
      have q := List.append_cancel_left eq.symm
      cases d
      · exact List.reverse_injective q
      · exact q
    exact card_le_one.mpr fun x hx y hy => (uniq x hx).trans (uniq y hy).symm
  have ex : ∃ l, R l := ⟨m,last⟩
  refine ⟨Nat.find ex,?_,Nat.find_min' ex last,Nat.find_spec ex,
    fun r hr => (lt_of_not_ge (Nat.find_min ex hr)).le⟩
  by_contra! h
  have sub : labs T u m (core T u a) d ⊆ sublist T u m (core T u a) d (seg T u a d (Nat.find ex)) := by
    intro L hl
    have eq : seg T u a d (8*u) = orient d (core T u a) := by
      unfold seg core
      rw [show start u a d (8*u) = a-4*u by cases d <;> simp [start] <;> omega]
    have hp := seg_pre T u a d h
    rw [eq] at hp
    exact mem_filter.mpr ⟨hl,hp.trans (List.prefix_append _ _)⟩
  exact big.not_ge ((card_le_card sub).trans (Nat.find_spec ex))

abbrev Cell (α : Type) := List α × ℕ × ℕ
def block (x : Cell α) (d : Bool) := if d then x.2.2 else x.2.1
def nbr (r : ℕ) := Icc (r-1) (r+1)
lemma nbr_card (r : ℕ) : (nbr r).card ≤ 3 := by rw [nbr,Nat.card_Icc]; omega
variable {x : Cell α}
def crit (σ : Orders K α) (T : ℤ → α) (u m k : ℕ) :=
  (cores σ T u).biUnion fun U => ((occ T u m U k).filter fun _ =>
    k < min (LL T u m U).card (RR T u m U).card).image fun q => (U,q)
lemma occ_pos (hu : 0 < u) (hK : 4*u ≤ K) (hm : 8*u ≤ m) (hx : x ∈ crit σ T u m k) :
    ∃ a, Cent σ T u a ∧ core T u a = x.1 ∧
      ∀ d, block x d = rank T u m x.1 d (ctx T u m a d) / k ∧ k < (labs T u m x.1 d).card := by
  obtain ⟨U,hU,hi⟩ := mem_biUnion.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
  obtain ⟨hocc,hbig⟩ := mem_filter.mp hq
  obtain ⟨⟨L,R⟩,hr,rfl⟩ := mem_image.mp hocc
  obtain ⟨-,b,hb,eb⟩ := mem_filter.mp hU
  obtain ⟨-,c,ec⟩ := mem_filter.mp hr
  let a := c+m-4*u
  change W T c (2*m-8*u) = L ++ U ++ R at ec
  rw [show c = a-m+4*u by unfold a; omega,W_split hm] at ec
  have el := mem_allWords.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hr).1).1).1
  have eu := mem_allWords.mp (mem_filter.mp hU).1
  change L.length = _ at el
  obtain ⟨e1,e2⟩ := List.append_inj ec (by simp [el,eu])
  obtain ⟨e3,e4⟩ := List.append_inj e1 (by simp [el])
  have copy := W_eq_iff_int.mp (eb.trans e4.symm)
  have hc := Cent.congr σ (T:=T) (T':=T) (j:=b) hu hK (d:=(a-4*u)-(b-4*u)) (fun z l r => copy z (by omega) (by omega)) hb
  rw [show b+((a-4*(u:ℤ))-(b-4*u)) = a by ring] at hc
  refine ⟨a,hc,e4,?_⟩
  intro d
  cases d
  · exact ⟨by change rkL T u m U L / k = rkL T u m U (ctx T u m a false) / k; rw [show ctx T u m a false = L from e3],(lt_min_iff.mp hbig).1⟩
  · exact ⟨by change rkR T u m U R / k = rkR T u m U (ctx T u m a true) / k; rw [show ctx T u m a true = R from e2],(lt_min_iff.mp hbig).2⟩

end Attractor.CC
