import Attractor.RunsCount
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}
variable [Zero α] [LinearOrder α] [Fintype α]
variable {k j : ℕ} {p : ℤ} {x : Cell α}

variable {P : Finset ℤ} {μ : ℤ → ℝ} {i : ℕ}
abbrev Pair (α : Type) := Cell α × ℤ

lemma pair_few (F : Finset (Pair α)) (p : ℤ)
    (h : ∀ z ∈ F, z.2 = p ∧ Nonempty (Wit T u k z.1 z.2)) : F.card ≤ 1296 := by
  have inj : Set.InjOn Prod.fst (↑F : Set (Pair α)) :=
    fun x hx y hy e => Prod.ext e ((h x hx).1.trans (h y hy).1.symm)
  rw [← card_image_of_injOn inj]
  apply reuse (T:=T) (u:=u) (k:=k) (p:=p)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  rw [← (h z hz).1]
  exact (h z hz).2

def flipCell (d : Bool) (x : Cell α) : Cell α :=
  (x.1,block x d,block x (!d),qblock x)
lemma flip_flip (x : Cell α) (d : Bool) : flipCell d (flipCell d x) = x := by cases d <;> rfl
def rest (y : Key) (_ : Group α) := (nbr y.1) ×ˢ ({y.2} : Finset ℕ)

lemma sub_sum {β : Type} (F : Finset β) (p : β → Prop) [DecidablePred p] (f : β → ℝ) :
    ∑ x ∈ (univ : Finset F).filter (fun x => p x.val), f x.val = ∑ x ∈ F.filter p, f x := by
  rw [sum_filter,sum_filter,← sum_coe_sort F]

lemma ctwo (M : Marked n T P μ) (B : Pot n T P μ d)
    (F : Finset (Pair α)) (l : Pair α → ℝ)
    (w : ∀ z : F, Wit T (2^i) k z.val.1 z.val.2)
    (h : ∀ z : F, z.val.2 ∈ P ∧ l z.val ≤ μ z.val.2 ∧ (w z).good d)
    (X : leaves T (2^i)) :
    ∑ z ∈ (univ : Finset F).filter (fun z => X ∈ (w z).A d), l z.val / B.Z i z.val.2 ≤ 1296 := by
  obtain ⟨J,hJ⟩ := leaf_window X
  let Q := P.filter (fun p => InW T (off d (2^i)) (id (2^i)) (64*2^i) p J)
  let D := (univ : Finset F).filter (fun z => X ∈ (w z).A d)
  have few (p : ℤ) : (D.filter fun z => z.val.2 = p).card ≤ 1296 := by
    rw [← card_image_of_injective _ (Subtype.val_injective (p:=fun x => x ∈ F))]
    apply pair_few (T:=T) (u:=2^i) (k:=k) _ p
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact ⟨(mem_filter.mp hy).2,⟨w y⟩⟩
  have hh := fibre_bound D Q (fun z => z.val.2) (fun z => l z.val / B.Z i z.val.2)
    (fun p => μ p / B.Z i p) 1296 (fun z hz =>
      ⟨mem_filter.mpr ⟨(h z).1,hJ (w z) (h z).2.2 (mem_filter.mp hz).2⟩,
        div_le_div_of_nonneg_right (h z).2.1 (B.pos i _ (h z).1).le⟩)
    (fun p hp => (div_pos (M.pos _ (mem_filter.mp hp).1) (B.pos i _ (mem_filter.mp hp).1)).le) few
  have hq : ∑ p ∈ Q, μ p / B.Z i p ≤ 1 := B.master i J
  norm_num at hh
  exact hh.trans (by linarith)

lemma leaves_bound (M : Marked n T P μ) (hu : 0 < u) :
    ((leaves T u).card : ℝ) ≤ 34 * mass P μ := by
  have h : ((leaves T u).card : ℝ) ≤ ((labs T u false).card:ℝ) + (labs T u true).card := by
    exact_mod_cast card_union_le _ _
  linarith [labs_card (d:=true) M hu,labs_card (d:=false) M hu]

def Q (j : ℕ) := (2:ℝ)^((j:ℝ)/3)
def decay (j : ℕ) := (2:ℝ)^(-(j:ℝ)/3)
lemma Qpos (j : ℕ) : 0 < Q j := by unfold Q; positivity
lemma qeq (j : ℕ) :
    (Q j)^2 / ((2^j:ℕ):ℝ) = decay j ∧ (Q j)⁻¹ = decay j := by
  have h : (Q j)^3 = ((2^j:ℕ):ℝ) := by
    unfold Q
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    push_cast
    rw [show (j:ℝ)/3*3 = j by ring,Real.rpow_natCast]
  have e : (Q j)⁻¹ = decay j := by
    unfold Q decay
    rw [neg_div,Real.rpow_neg (by norm_num)]
  rw [← h,← e]
  have := Qpos j
  exact ⟨by field_simp,rfl⟩

lemma level (M : Marked n T P μ) (B : Pot n T P μ d)
    (F : Finset (Pair α)) (l : Pair α → ℝ)
    (w : ∀ z : F, Wit T (2^i) (2^j) z.val.1 z.val.2)
    (h : ∀ z : F, z.val.2 ∈ P ∧ l z.val ≤ μ z.val.2 ∧ (w z).good d)
    (nn : ∀ z ∈ F, 0 ≤ l z)
    (cell : ∀ c, ∑ z ∈ F.filter (fun z => z.1 = c), l z ≤ 1)
    (small : ∀ z ∈ F, B.Z i z.2 ≤ Q j * B.Z (i+7) z.2) :
    ∑ z ∈ F, l z ≤ 300000 * mass P μ * decay j := by
  let L := leaves T (2^i)
  let A (z : F) := (w z).A d
  let N := univ.image A
  let g (x : L) := group x.val
  let r (x : L) := rk L x.val
  let Y := univ.image fun z : F => (w z).Y d
  let y (z : F) : Y := ⟨_,mem_image_of_mem _ (mem_univ z)⟩
  let c (z : F) := flipCell d z.val.1
  have trees : ∀ a ∈ N, TreeNode a := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    exact (w z).tree d
  have parts (z : F) : part g (A z) (c z).1 = A z :=
    filter_true_of_mem fun _ ha => (w z).part d ha
  have hint : ∀ a ∈ N, ∀ G, ∃ lo, ∀ x ∈ part g a G, lo ≤ r x ∧ r x < lo + (part g a G).card := by
    intro a ha G
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    by_cases e : G = (c z).1
    · rw [e,parts]; exact interval ((w z).tree d)
    · have emp : part g (A z) G = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨hz,hg⟩ := mem_filter.mp ht
        exact e (hg.symm.trans ((w z).part d hz))
      simp [emp]
  obtain ⟨wt,wt0,tot,wtb⟩ := weights (Y:=↥Y) Subtype.val Subtype.val_injective B i (2^j)
  have hc (C : Cell α) :
      ∑ z ∈ (univ : Finset F).filter (fun z => c z = C), l z.val ≤ 1 := by
    have eq (z : F) : c z = C ↔ z.val.1 = flipCell d C :=
      ⟨fun e => by rw [← e]; exact (flip_flip _ _).symm,
       fun e => by unfold c; rw [e,flip_flip]⟩
    simp_rw [eq]
    exact (sub_sum F (fun z => z.1 = flipCell d C) l).trans_le (cell (flipCell d C))
  have hkey (z : F) : (c z).2.2 ∈ rest (α:=α) (y z).val (c z).1 :=
    mem_product.mpr ⟨mem_nbr ((w z).adj (!d)),mem_singleton.mpr rfl⟩
  have H := one_level g r (2^j) (by positivity) N
    (fun a ha b hb => laminar (trees a ha) (trees b hb)) hint
    c A y (fun z => l z.val) (fun z => B.Z i z.val.2) (fun z => B.Z (i+7) z.val.2)
    (fun z => mem_image_of_mem _ (mem_univ z)) (fun z => nn _ z.2)
    (fun z => B.pos i _ (h z).1) hc
    (fun z => by rw [parts]; exact (w z).width (h z).2.2)
    (fun z => by rw [parts]; exact ⟨_,(w z).member d,(w z).adj d⟩)
    (fun v => rest v.val) (fun v G => by simpa [rest] using nbr_card v.val.1) hkey
    1296 (ctwo M B F l w h) wt wt0 (fun z => wtb (w z) (h z).2.2 (y z) rfl) (Q j) (Qpos j)
  rw [filter_true_of_mem (fun z _ => small _ z.2),sum_coe_sort, Fintype.card_coe,
    (qeq j).1,div_eq_mul_inv,(qeq j).2] at H
  have hL := leaves_bound M (show 0 < 2^i by positivity)
  have pos : 0 ≤ decay j := by unfold decay; positivity
  have G := (mass_pos M).2
  apply H.trans
  nlinarith only [mul_le_mul_of_nonneg_right tot pos,mul_le_mul_of_nonneg_right hL pos,
    mul_nonneg (show 0 ≤ mass P μ by linarith) pos]

end Attractor.RC
