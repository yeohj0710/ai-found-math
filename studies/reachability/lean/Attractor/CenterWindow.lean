import Attractor.CenterWitness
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
abbrev Pair (α : Type) := Cell α × ℤ

structure Pot (n : ℕ) (T : ℤ → α) (P : Finset ℤ) (μ : ℤ → ℝ) (d : Dir) where
  J : ℕ → Finset ℤ
  wt : ℕ → ℤ → ℝ
  nn : ∀ i a, 0 ≤ wt i a
  total : ∀ i, ∑ a ∈ J i, wt i a = mass P μ
  pos : ∀ i, ∀ p ∈ P, 0 < zpot T (off d) (spanD d) J wt i p
  master : ∀ i a, ∑ p ∈ P.filter (fun p => InW T (off d (2^i)) (spanD d (2^i)) (64*2^i) p a),
        μ p / zpot T (off d) (spanD d) J wt i p ≤ 1
  tele : ∀ N : ℕ, ∑ i ∈ range N, ∑ p ∈ P,
          μ p * max 0 (Real.logb 2 (zpot T (off d) (spanD d) J wt i p / zpot T (off d) (spanD d) J wt (i+7) p)) ≤
        400 * mass P μ * (Real.logb 2 (n + 2 : ℝ) + N)

def Pot.Z (B : Pot n T P μ v) := zpot T (off v) (spanD v) B.J B.wt

lemma get_pot (M : Marked n T P μ) (d : Dir) : Nonempty (Pot n T P μ d) := by
  have hd : IsDirection (off d) (spanD d) := by
    cases d
    · exact .inl fun _ => ⟨rfl,rfl⟩
    · exact .inr (.inr fun _ => ⟨rfl,rfl⟩)
    · exact .inr (.inl fun _ => ⟨rfl,rfl⟩)
  obtain ⟨J,w,q,r,s,m,t⟩ := pot_exists M hd
  exact ⟨⟨J,w,q,r,fun i p hp => (M.pos p hp).trans_le (s i p hp).1,m,t⟩⟩


lemma fibre_bound {β γ : Type} [DecidableEq γ] (F : Finset β) (P : Finset γ) (p : β → γ)
    (f : β → ℝ) (g : γ → ℝ) (K : ℕ)
    (h : ∀ a ∈ F, p a ∈ P ∧ f a ≤ g (p a))
    (nn : ∀ q ∈ P, 0 ≤ g q)
    (few : ∀ q, (F.filter fun a => p a = q).card ≤ K) :
    ∑ a ∈ F, f a ≤ K * ∑ q ∈ P, g q := by
  rw [← sum_fiberwise_of_maps_to (g:=p) (fun a ha => (h a ha).1) f,mul_sum]
  apply sum_le_sum
  intro q hq
  calc
    _ ≤ ∑ _a ∈ F.filter (fun a => p a = q), g q := sum_le_sum fun a ha => by
      obtain ⟨l,r⟩ := mem_filter.mp ha
      exact (h a l).2.trans_eq (congrArg g r)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast few q) (nn _ hq)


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


lemma leaf_pos (hu : 0 < u) (hK : 4*u ≤ K) (hm : 8*u ≤ m) (z : X σ T u m d) :
    ∃ a, Cent σ T u a ∧ leaf T u m d a = z.val := by
  obtain ⟨hc,hl⟩ := leafmem.mp z.2
  obtain ⟨a,e,f⟩ := realize hm (mem_allWords.mp (mem_filter.mp hc).1) hl
  obtain ⟨-,b,hb,g⟩ := mem_filter.mp hc
  have cp := W_eq_iff_int.mp (g.trans e.symm)
  have h := Cent.congr σ hu hK (j:=b) (d:=(a-4*u)-(b-4*u)) (T':=T)
    (fun x l r => cp x (by omega) (by omega)) hb
  rw [show b+((a-4*(u:ℤ))-(b-4*u)) = a by ring] at h
  exact ⟨a,h,Prod.ext e f⟩

lemma card_mass {β : Type} (M : Marked n T P μ) (F : Finset β) (R : ℤ → Finset β)
    (h : ∀ z ∈ F, ∃ a l, 0 < l ∧ ∀ c, W T c l = W T a l → ∀ p, c ≤ p → p < c+l → z ∈ R p) :
    (F.card : ℝ) ≤ ∑ p ∈ P, μ p * (R p).card := by
  have one (z) (hz : z ∈ F) : 1 ≤ ∑ p ∈ P.filter (fun p => z ∈ R p), μ p := by
    obtain ⟨a,l,hl,ok⟩ := h z hz
    refine (M.cov a l hl).trans (sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => (M.pos p (mem_filter.mp hp).1).le)
    intro p hp
    obtain ⟨hp,c,e,l,r⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,ok c e p l r⟩
  calc
    _ = ∑ _z ∈ F, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum one
    _ ≤ _ := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (M.pos p hp).le
      exact_mod_cast card_le_card (show F.filter (fun z => z ∈ R p) ⊆ R p from fun _ h => (mem_filter.mp h).2)

def loadC (σ : Orders K α) (T : ℤ → α) (u : ℕ) (P : Finset ℤ) (μ : ℤ → ℝ) :=
  ∑ p ∈ P, μ p * (pool σ T u (p-128*u)).card
lemma leaves_bound (M : Marked n T P μ) (hu : 0 < u) (hK : 4*u ≤ K)
    (hm : 8*u ≤ m) (h' : m ≤ 42*u) (σ : Orders K α) (d : Bool) :
    ((leaves σ T u m d).card : ℝ) ≤ loadC σ T u P μ := by
  let R (p : ℤ) := (pool σ T u (p-128*u)).image (leaf T u m d)
  refine (card_mass M _ R ?_).trans (sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast card_image_le) (M.pos p hp).le)
  intro z hz
  obtain ⟨a,hc,ez⟩ := leaf_pos hu hK hm (⟨z,hz⟩ : X σ T u m d)
  refine ⟨start u a d m,m,by omega,fun c e p l r => ?_⟩
  let s := c-start u a d m
  have cp := W_eq_iff_int.mp e.symm
  have C := Cent.congr σ hu hK (j:=a) (d:=s) (T':=T)
    (fun x h1 h2 => cp x (by cases d <;> simp [start] <;> omega) (by cases d <;> simp [start] <;> omega)) hc
  refine mem_image.mpr ⟨a+s,mem_filter.mpr ⟨mem_Icc.mpr ?_,C⟩,?_⟩
  · cases d <;> simp [s,start] <;> omega
  change leaf T u m d a = z at ez
  rw [← ez]
  have sub (x : ℤ) (l : ℕ) (h1 : start u a d m ≤ x) (h2 : x+l ≤ start u a d m+m) :=
    W_sub e.symm x l h1 h2
  apply Prod.ext
  · have h := sub (a-4*u) (8*u) (by cases d <;> simp [start] <;> omega) (by cases d <;> simp [start] <;> omega)
    change W T (a+s-4*u) (8*u) = W T (a-4*u) (8*u)
    rw [h]; congr 1; unfold s; ring
  · change ctx T u m (a+s) d = ctx T u m a d
    cases d
    · have h := sub (a-m+4*u) (m-8*u) (by simp [start]; omega) (by simp [start]; omega)
      simp only [ctx,Bool.false_eq_true,↓reduceIte,h]; congr 1; unfold s; ring
    · have h := sub (a+4*u) (m-8*u) (by simp [start]; omega) (by simp [start]; omega)
      simp only [ctx,↓reduceIte,h]; congr 1; unfold s; ring

def tree (σ : Orders K α) (T : ℤ → α) (u m : ℕ) (v : Dir) (a : ℤ) (r : ℕ) :=
  node σ T u m (side v) (seg T u a (side v) r)
lemma small (hm : 8*u ≤ m) (h' : m ≤ 42*u) (f : Fit u m a p v l)
    (e : seg T u a (side v) l <+: book (side v) (core T u b) (ctx T u m b (side v))) :
    InW T (off v u) (spanD v u) (64*u) p (start u b (side v) m) ∧
    W T (a-2*u) (4*u) = W T (b-2*u) (4*u) := by
  rw [book_eq hm] at e
  have eq := seg_eq (pre_eq e (seg_pre T u b (side v) f.len) (by rw [seg_len,seg_len]))
  have cp := W_eq_iff_int.mp eq
  rw [show start u b (side v) l - start u a (side v) l = b-a by cases side v <;> simp [start] <;> ring] at cp
  have := f.lo
  have := f.hi
  have := f.len
  have := f.patchL
  have := f.patchR
  constructor
  · refine ⟨p+off v u+(b-a),?_,?_,fun i hi => ?_⟩
    · cases h : side v <;> simp [h,start] at * <;> omega
    · cases h : side v <;> simp [h,start] at * <;> omega
    rw [cp (p+off v u+i) (by omega) (by omega)]
    congr 1; ring
  · apply W_eq_iff_int.mpr
    rw [show b-2*(u:ℤ)-(a-2*u) = b-a by ring]
    exact fun x h1 h2 => cp x (by omega) (by omega)

lemma large (hu : 0 < u) (hK : 4*u ≤ K) (hm : 8*u ≤ m) (hc : Cent σ T u a)
    (f : Fit u m a p v l) (h : InW T (off v (128*u)) (spanD v (128*u)) (64*(128*u)) p b) :
    ∃ z ∈ tree σ T u m v a l, ∃ t ∈ pool σ T u b,
      leaf T u m (side v) t = z.val ∧ ctx T u m t (!(side v)) = ctx T u m a (!(side v)) := by
  obtain ⟨c,h1,h2,cp⟩ := h
  let s := c-(p+off v (128*u))
  have e : W T (p+off v (128*u)) (spanD v (128*u)) = W T c (spanD v (128*u)) :=
    W_eq_iff.mpr fun i hi => (cp i hi).symm
  have := f.patchL
  have := f.patchR
  have := f.left
  have := f.right
  have H := Cent.congr σ hu hK (j:=a) (d:=s) (T':=T)
    (fun z l r => W_eq_iff_int.mp e z (by omega) (by omega)) hc
  refine ⟨⟨_,leaf_mem hm H (side v)⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,a+s,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold s; omega,by unfold s; omega⟩,H⟩,rfl,?_⟩
  · change seg T u a (side v) l <+: book (side v) (core T u (a+s)) (ctx T u m (a+s) (side v))
    rw [book_eq hm,seg_move s (fun x l r => W_eq_iff_int.mp e x (by omega) (by omega))]
    exact seg_pre _ _ _ _ f.len
  · have eq := W_sub e _ _ f.oppL f.oppR
    change W T _ _ = W T (other u m a (side v)+s) _ at eq
    cases h : side v <;> simp [ctx,h,other] at eq ⊢ <;> rw [eq] <;> congr 1 <;> ring

end Attractor.CC
