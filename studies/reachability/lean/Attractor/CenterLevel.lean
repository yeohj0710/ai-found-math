import Attractor.CenterWindow
open Finset Classical
noncomputable section
namespace Attractor.CC

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α]
variable {T : ℤ → α} {K n u m k i j : ℕ} {σ : Equiv.Perm (Key K α)}
variable {a b p t : ℤ} {d : Bool} {P : Finset ℤ} {μ : ℤ → ℝ}
set_option maxHeartbeats 1600000
variable {U L : List α} {l : ℕ}
variable {x : Cell α}
variable {v : Dir}

lemma sub_sum {β : Type} (F : Finset β) (p : β → Prop) [DecidablePred p] (f : β → ℝ) :
    ∑ x ∈ (univ : Finset F).filter (fun x => p x.val), f x.val = ∑ x ∈ F.filter p, f x := by
  rw [sum_filter,sum_filter,← sum_coe_sort F]

lemma reuse {F : Finset (Pair α)} (w : ∀ z : F, Wit σ T u m k z.val.1 z.val.2)
    (D : Finset F) (p : ℤ) (hp : ∀ z ∈ D, z.val.2 = p) :
    D.card ≤ 9 * (D.image fun z => (w z).a).card := by
  let f (z : F) := (w z).a
  have few (a : ℤ) : (D.filter fun z => f z = a).card ≤ 9 := by
    let r (d) := rank T u m (core T u a) d (ctx T u m a d) / k
    let R := nbr (r false) ×ˢ nbr (r true)
    refine le_trans (b:=R.card) ?_ ?_
    · refine card_le_card_of_injOn (fun z => z.val.1.2) ?_ ?_
      · intro z hz
        have e : (w z).a = a := (mem_filter.mp hz).2
        have h (d) : block z.val.1 d ∈ nbr (r d) := by
          have h := (w z).adj d
          rw [← (w z).grp,e] at h
          exact h
        exact mem_product.mpr ⟨h false,h true⟩
      · intro z hz y hy e
        obtain ⟨hz,ez⟩ := mem_filter.mp hz
        obtain ⟨hy,ey⟩ := mem_filter.mp hy
        refine Subtype.ext (Prod.ext (Prod.ext ?_ e) ((hp z hz).trans (hp y hy).symm))
        rw [← (w z).grp,← (w y).grp,show (w z).a = (w y).a from ez.trans ey.symm]
    · rw [card_product]; exact Nat.mul_le_mul (nbr_card _) (nbr_card _)
  calc
    D.card = ∑ a ∈ D.image f, (D.filter fun z => f z = a).card :=
      card_eq_sum_card_fiberwise (fun z hz => mem_image_of_mem f hz)
    _ ≤ ∑ _a ∈ D.image f, 9 := sum_le_sum fun a _ => few a
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

lemma Wit.ok (w : Wit σ T u m k x p) (e : w.v = v) :
    Fit u m w.a p v w.r ∧ k ≤ (sublist T u m x.1 (side v) (seg T u w.a (side v) w.r)).card := by
  subst v; exact ⟨w.fit,w.wide⟩

lemma ctwo (M : Marked n T P μ) (B : Pot n T P μ v) (hK : 4*2^i ≤ K)
    (hm : 8*2^i ≤ m) (h' : m ≤ 42*2^i)
    (F : Finset (Pair α)) (l : Pair α → ℝ)
    (w : ∀ z : F, Wit σ T (2^i) m k z.val.1 z.val.2)
    (h : ∀ z : F, z.val.2 ∈ P ∧ l z.val ≤ μ z.val.2 ∧ (w z).v = v)
    (X₀ : X σ T (2^i) m (side v)) :
    ∑ z ∈ (univ : Finset F).filter (fun z => X₀ ∈ tree σ T (2^i) m v (w z).a (w z).r),
      l z.val / B.Z i z.val.2 ≤ 225000 := by
  let u := 2^i
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨b,hb,eb⟩ := leaf_pos hu hK hm X₀
  let D := (univ : Finset F).filter (fun z => X₀ ∈ tree σ T u m v (w z).a (w z).r)
  let J := start u b (side v) m
  let S := P.filter (fun p => InW T (off v u) (spanD v u) (64*u) p J)
  have sm (z) (hz : z ∈ D) :
      InW T (off v u) (spanD v u) (64*u) z.val.2 J ∧
      W T ((w z).a-2*u) (4*u) = W T (b-2*u) (4*u) := by
    apply small hm h' ((w z).ok (h z).2.2).1
    have he := (mem_filter.mp (mem_filter.mp hz).2).2
    rw [← eb] at he
    exact he
  have few (p : ℤ) : (D.filter fun z => z.val.2 = p).card ≤ 225000 := by
    let E := D.filter fun z => z.val.2 = p
    refine (reuse w E p (fun z hz => (mem_filter.mp hz).2)).trans (Nat.mul_le_mul_left 9 (show _ ≤ 25000 from ?_))
    apply patch_few (σ:=σ) (T:=T) (a:=p-128*u) hu
    · intro t ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      rw [← (mem_filter.mp hz).2]
      exact mem_filter.mpr ⟨(w z).loc,(w z).cen⟩
    · intro a ha c hc
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      exact (sm z (mem_filter.mp hz).1).2.trans (sm y (mem_filter.mp hy).1).2.symm
  have hh := fibre_bound D S (fun z => z.val.2) (fun z => l z.val / B.Z i z.val.2)
    (fun p => μ p / B.Z i p) 225000 (fun z hz =>
      ⟨mem_filter.mpr ⟨(h z).1,(sm z hz).1⟩,
        div_le_div_of_nonneg_right (h z).2.1 (B.pos i _ (h z).1).le⟩)
    (fun p hp => (div_pos (M.pos _ (mem_filter.mp hp).1) (B.pos i _ (mem_filter.mp hp).1)).le) few
  have hq : ∑ p ∈ S, μ p / B.Z i p ≤ 1 := B.master i J
  norm_num at hh
  exact hh.trans (by linarith)

def loadJ (B : Pot n T P μ v) (σ : Orders K α) (i : ℕ) :=
  ∑ b ∈ B.J (i+7), B.wt (i+7) b * (pool σ T (2^i) b).card
lemma weights {Y : Type} [Fintype Y] (f : Y → List α) (hf : Function.Injective f)
    (B : Pot n T P μ v) (σ : Orders K α) (hK : 4*2^i ≤ K) (hm : 8*2^i ≤ m) :
    ∃ wt : X σ T (2^i) m (side v) → Y → ℝ, (∀ z y, 0 ≤ wt z y) ∧
      (∑ z, ∑ y, wt z y) ≤ loadJ B σ i ∧
      ∀ {a p r}, Cent σ T (2^i) a → Fit (2^i) m a p v r →
        ∀ y, f y = ctx T (2^i) m a (!(side v)) → B.Z (i+7) p ≤ below wt (tree σ T (2^i) m v a r) y := by
  let u := 2^i
  let Z := X σ T u m (side v)
  let ev (b : ℤ) (z : Z) (y : Y) := ∃ t ∈ pool σ T u b, leaf T u m (side v) t = z.val ∧
    ctx T u m t (!(side v)) = f y
  let cost (b) (z : Z) (y : Y) := if ev b z y then B.wt (i+7) b else 0
  have nn (b z y) : 0 ≤ cost b z y := by unfold cost; split; exact B.nn _ _; exact le_rfl
  refine ⟨fun z y => ∑ b ∈ B.J (i+7), cost b z y,
    fun z y => sum_nonneg fun b _ => nn b z y,?_,?_⟩
  · rw [← Fintype.sum_prod_type' (fun z y => ∑ b ∈ B.J (i+7), cost b z y),sum_comm]
    apply sum_le_sum
    intro b _
    change ∑ p : Z × Y, cost b p.1 p.2 ≤ _
    unfold cost
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (B.nn _ _)
    apply Nat.cast_le.mpr
    let g (p : Z × Y) := (p.1.val,f p.2)
    have inj : Function.Injective g := fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (hf (congrArg Prod.snd e))
    rw [← card_image_of_injective _ inj]
    refine le_trans (card_le_card ?_) (card_image_le (f:=fun t => (leaf T u m (side v) t,ctx T u m t (!(side v)))))
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨t,ht,l,r⟩ := (mem_filter.mp hz).2
    exact mem_image.mpr ⟨t,ht,Prod.ext l r⟩
  · intro a p r hc fit y e
    rw [below,sum_comm,Pot.Z,zpot,sum_filter]
    apply sum_le_sum
    intro b _
    split
    · rename_i h
      rw [show (2:ℕ)^(i+7) = 128*2^i by ring] at h
      obtain ⟨z,hz,t,ht,l,q⟩ := large (by positivity) hK hm hc fit h
      have eq : cost b z y = B.wt (i+7) b := ite_eq_left ⟨t,ht,l,q.trans e.symm⟩
      exact eq.ge.trans (single_le_sum (f:=fun z => cost b z y) (fun z _ => nn b z y) hz)
    · exact sum_nonneg fun z _ => nn b z y

def flipCell (d : Bool) (x : Cell α) : Cell α := (x.1,block x d,block x (!d))
lemma flip_flip (x : Cell α) (d : Bool) : flipCell d (flipCell d x) = x := by cases d <;> rfl
def budget (B : Pot n T P μ v) (σ : Orders K α) (i : ℕ) :=
  15 * loadJ B σ i + 225000 * loadC σ T (2^i) P μ

lemma level (M : Marked n T P μ) (B : Pot n T P μ v) (hK : 4*2^i ≤ K)
    (hm : 8*2^i ≤ m) (h' : m ≤ 42*2^i)
    (F : Finset (Pair α)) (l : Pair α → ℝ)
    (w : ∀ z : F, Wit σ T (2^i) m (2^j) z.val.1 z.val.2)
    (h : ∀ z : F, z.val.2 ∈ P ∧ l z.val ≤ μ z.val.2 ∧ (w z).v = v)
    (nn : ∀ z ∈ F, 0 ≤ l z)
    (cell : ∀ c, ∑ z ∈ F.filter (fun z => z.1 = c), l z ≤ 1)
    (sm : ∀ z ∈ F, B.Z i z.2 ≤ Q j * B.Z (i+7) z.2) :
    ∑ z ∈ F, l z ≤ budget B σ i * decay j := by
  let u := 2^i
  let d := side v
  let A (z : F) := tree σ T u m v (w z).a (w z).r
  let N := univ.image A
  let key (z : F) := ctx T u m (w z).a (!d)
  let Y := univ.image key
  let y (z : F) : Y := ⟨_,mem_image_of_mem key (mem_univ z)⟩
  let c (z : F) := flipCell d z.val.1
  obtain ⟨wt,wt0,tot,wtb⟩ := weights (Y:=↥Y) Subtype.val Subtype.val_injective B σ hK hm
  have hc (C : Cell α) :
      ∑ z ∈ (univ : Finset F).filter (fun z => c z = C), l z.val ≤ 1 := by
    have eq (z : F) : c z = C ↔ z.val.1 = flipCell d C :=
      ⟨fun e => by rw [← e]; exact (flip_flip _ _).symm,
       fun e => by unfold c; rw [e,flip_flip]⟩
    simp_rw [eq]
    exact (sub_sum F (fun z => z.1 = flipCell d C) l).trans_le (cell (flipCell d C))
  let rest (y : Y) (U : List α) := nbr (rank T u m U (!d) y.val / 2^j)
  have big (z : F) : 2^j ≤ (part grp (A z) (c z).1).card := by
    have hg : (c z).1 ∈ cores σ T u := by
      change z.val.1.1 ∈ _
      rw [← (w z).grp]
      exact mem_filter.mpr ⟨mem_allWords.mpr (by simp [core,u]),_,(w z).cen,rfl⟩
    unfold A tree
    rw [part_card hg]
    exact ((w z).ok (h z).2.2).2
  have first (z : F) : ∃ X₀ ∈ part grp (A z) (c z).1,
      (c z).2.1 ≤ num X₀ / 2^j + 1 ∧ num X₀ / 2^j ≤ (c z).2.1 + 1 := by
    let t : X σ T u m d := ⟨_,leaf_mem hm (w z).cen d⟩
    refine ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(w z).grp⟩,?_⟩
    · change seg T u (w z).a d (w z).r <+: book d (core T u (w z).a) (ctx T u m (w z).a d)
      rw [book_eq hm]
      exact seg_pre _ _ _ _ ((w z).ok (h z).2.2).1.len
    · have e : num t = rank T u m z.val.1.1 d (ctx T u m (w z).a d) := by rw [← (w z).grp]; rfl
      rw [e]
      obtain ⟨a,b⟩ := mem_Icc.mp ((w z).adj d)
      exact ⟨b,Nat.sub_le_iff_le_add.mp a⟩
  have H := one_level grp num (2^j) (by positivity) N
    (by
      intro a ha b hb
      obtain ⟨z,_,rfl⟩ := mem_image.mp ha
      obtain ⟨q,_,rfl⟩ := mem_image.mp hb
      exact laminar _ _ _ _ _ _ _)
    (by
      intro a ha
      obtain ⟨z,_,rfl⟩ := mem_image.mp ha
      exact hint _ _ _ _ _ _)
    c A y (fun z => l z.val) (fun z => B.Z i z.val.2) (fun z => B.Z (i+7) z.val.2)
    (fun z => mem_image_of_mem _ (mem_univ z)) (fun z => nn _ z.2)
    (fun z => B.pos i _ (h z).1) hc big first rest (fun _ _ => nbr_card _)
    (fun z => (w z).adj (!d)) 225000 (ctwo M B hK hm h' F l w h)
    wt wt0 (fun z => wtb (w z).cen ((w z).ok (h z).2.2).1 (y z) rfl) (Q j) (Qpos j)
  rw [filter_true_of_mem (fun z _ => sm _ z.2),sum_coe_sort,Fintype.card_coe,
    (qeq j).1,div_eq_mul_inv,(qeq j).2] at H
  have hL := leaves_bound M (by positivity) hK hm h' σ d
  have pos : 0 ≤ decay j := by unfold decay; positivity
  apply H.trans
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right tot pos,mul_le_mul_of_nonneg_right hL pos]
end Attractor.CC
