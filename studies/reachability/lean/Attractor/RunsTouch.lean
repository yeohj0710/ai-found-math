import Attractor.RunsLevel
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T : ℤ → α} {u n m : ℕ} {d : Bool}
variable [Zero α] [LinearOrder α] [Fintype α]
variable {k j i N B : ℕ} {p : ℤ} {x : Cell α}
variable {P : Finset ℤ} {μ : ℤ → ℝ}

def specialAt (T : ℤ → α) (i j : ℕ) (p : ℤ) :=
  ∃ x, ∃ w : Wit T (2^i) (2^j) x p, w.special

def scale (i j : ℕ) := min i (i+6-j)

lemma touch_scale (h : specialAt T i j p) :
    j ≤ i+6 ∧ ∃ a b : ℤ, a-1 ≤ p ∧ p ≤ b ∧
      a+8*↑(2^i : ℕ) ≤ b ∧ b < a+64*↑(2^i : ℕ) ∧
      ∃ f v, IsRun T (↑(2^scale i j : ℕ)) a b f v := by
  obtain ⟨x,w,l,r,q⟩ := h
  have m := w.med
  have pos := m.pat.pos
  have hq : 2^j ≤ (w.b-w.a).toNat / per w.f :=
    le_of_not_gt fun lt => q (w.quo.symm.trans (Nat.div_eq_of_lt lt))
  have hi := m.hi
  have low := (Nat.le_div_iff_mul_le pos).mp hq
  have hmul : 2^j * per w.f < 2^(i+6) := by
    rw [pow_add]
    norm_num
    have := m.lo
    omega
  have ji : j ≤ i+6 := by
    have hj : 2^j ≤ 2^j * per w.f := by simpa using Nat.mul_le_mul_left (2^j) pos
    exact le_of_not_gt fun hh => (hj.trans_lt hmul).not_ge (Nat.pow_le_pow_right (by decide) hh.le)
  have le : per w.f ≤ 2^scale i j := by
    unfold scale
    rcases le_total i (i+6-j) with e|e
    · rw [min_eq_left e]; exact m.pat.le
    · rw [min_eq_right e]
      rw [show i+6 = j+(i+6-j) by omega,pow_add] at hmul
      exact (lt_of_mul_lt_mul_left hmul (by positivity)).le
  have sm : (2:ℕ)^scale i j ≤ 2^i := Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  have mm := m.run
  exact ⟨ji,w.a,w.b,l,r,m.lo,m.hi,w.f,per w.f,mm.pos,by exact_mod_cast le,
    by have := m.lo; omega,mm.per,mm.agree,mm.left,mm.right⟩

lemma log_sep {a b : ℤ} (l : a + 8*↑(2^i : ℕ) ≤ b)
    (r : b < a + 64*↑(2^j : ℕ)) : i < j+4 := by
  by_contra! h
  have hh : (2:ℕ)^(j+4) ≤ 2^i := Nat.pow_le_pow_right (by decide) h
  rw [pow_add] at hh
  norm_num at hh
  omega

def bucket (z : ℕ × ℕ) := (scale z.1 z.2, z.1 % 4, z.2 % 7)

lemma few_bucket (F : Finset (ℕ × ℕ)) (b : ℕ × ℕ × ℕ)
    (h : ∀ z ∈ F, specialAt T z.1 z.2 p ∧ bucket z = b) : F.card ≤ 3 := by
  let t : ℤ := ↑(2^b.1 : ℕ)
  have ex (z : F) : z.val.2 ≤ z.val.1+6 ∧ ∃ a c : ℤ, a-1 ≤ p ∧ p ≤ c ∧
      a+8*↑(2^z.val.1 : ℕ) ≤ c ∧ c < a+64*↑(2^z.val.1 : ℕ) ∧
      ∃ f v, IsRun T t a c f v := by
    obtain ⟨hz,eq⟩ := h z z.2
    unfold t
    rw [← eq]
    exact touch_scale hz
  choose a c hl hr lo hi run using fun z => (ex z).2
  let I (z : F) := (a z,c z)
  have inj : Function.Injective I := by
    intro z y eq
    have e1 : a z = a y := congrArg Prod.fst eq
    have e2 : c z = c y := congrArg Prod.snd eq
    have r := hi z
    have l := lo z
    rw [e1,e2] at r l
    have s := log_sep l (hi y)
    have u := log_sep (lo y) r
    have m := (h z z.2).2.trans (h y y.2).2.symm
    simp only [bucket,Prod.mk.injEq,scale] at m
    have := (ex z).1
    have := (ex y).1
    apply Subtype.ext
    exact Prod.ext (by omega) (by omega)
  let D := univ.image I
  have spec (x : ℤ × ℤ) (hx : x ∈ D) :
      (x.1-1 ≤ p ∧ p ≤ x.2) ∧ ∃ f v, IsRun T t x.1 x.2 f v := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact ⟨⟨hl z,hr z⟩,run z⟩
  have hd : D.card ≤ 3 := by
    refine few_touch (t:=t) (p:=p) D ?_ (fun x hx => (spec x hx).1) ?_ (by unfold t; positivity)
    · intro x hx
      obtain ⟨_,_,m⟩ := (spec x hx).2
      exact m.long
    · intro x hx y hy c h1 h2 h3 h4
      obtain ⟨_,_,m⟩ := (spec x hx).2
      obtain ⟨_,_,n⟩ := (spec y hy).2
      obtain ⟨e,f,_⟩ := runs_overlap m n c h1 h2 h3 h4
      exact Prod.ext e f
  simpa [D,card_image_of_injective _ inj] using hd

lemma special_count (T : ℤ → α) (p : ℤ) (N B : ℕ) :
    (((range N ×ˢ range B).filter (fun z => specialAt T z.1 z.2 p)).card : ℝ) ≤ 84*N := by
  let F := (range N ×ˢ range B).filter (fun z => specialAt T z.1 z.2 p)
  let G := range N ×ˢ (range 4 ×ˢ range 7)
  have maps : ∀ z ∈ F, bucket z ∈ G := by
    intro z hz
    have l := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).1
    exact mem_product.mpr ⟨mem_range.mpr ((min_le_left _ _).trans_lt l),
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 4)),
      mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 7))⟩⟩
  have one (b : ℕ × ℕ × ℕ) : (F.filter (fun z => bucket z = b)).card ≤ 3 :=
    few_bucket (T:=T) (p:=p) _ b fun z hz => ⟨(mem_filter.mp (mem_filter.mp hz).1).2,
      (mem_filter.mp hz).2⟩
  have ht := sum_le_sum (s:=G) (fun b _ => one b)
  rw [← card_eq_sum_card_fiberwise (f:=bucket) maps] at ht
  have hh : F.card ≤ 84*N := by simpa [G,mul_assoc,mul_comm,mul_left_comm] using ht
  exact_mod_cast hh

end Attractor.RC
