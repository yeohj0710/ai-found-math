import Attractor.RunsEvent
import Attractor.OneLevel
import Attractor.Levels
import Attractor.Touch
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}
variable [Zero α] [LinearOrder α] [Fintype α]
variable {k j : ℕ} {p : ℤ} {x : Cell α}

def nbr (r : ℕ) := Icc (r-1) (r+1)
lemma mem_nbr {z r : ℕ} (h : near z r) : z ∈ nbr r := by
  unfold near at h; exact mem_Icc.mpr ⟨by omega,by omega⟩
lemma nbr_card (r : ℕ) : (nbr r).card ≤ 3 := by rw [nbr,Nat.card_Icc]; omega

lemma reuse (F : Finset (Cell α)) (h : ∀ x ∈ F, Nonempty (Wit T u k x p)) :
    F.card ≤ 1296 := by
  let Can (x : Cell α) (s : ℤ) (g : ℤ → α) :=
    ∃ w : Wit T u k x p, w.a = s ∧ w.f = g
  apply pack (T:=T) (u:=u) (d:=false) F (p-80*u) 143 9 Can
  · intro x hx
    obtain ⟨w⟩ := h x hx
    have := w.low
    have := w.high
    have := w.med.hi
    exact ⟨w.a,w.f,w.med.edge false,by omega,by omega,w,rfl,rfl⟩
  intro s g
  let B := F.filter fun z => Can z s g
  rcases B.eq_empty_or_nonempty with e|⟨z,hz⟩
  · change B.card ≤ 9; simp [e]
  obtain ⟨w,rfl,rfl⟩ := (mem_filter.mp hz).2
  let r (d : Bool) := rk (leaves T u) (label T u w.a w.b w.f d) / k
  let R : Finset (Cell α) := {orb w.f} ×ˢ (nbr (r false) ×ˢ (nbr (r true) ×ˢ {qblock z}))
  have sub : B ⊆ R := by
    intro y hy
    obtain ⟨v,e,l⟩ := (mem_filter.mp hy).2
    have eb := (med_eq (d:=false) v.med w.med e).2.1
    have m (d : Bool) : block y d ∈ nbr (r d) := by
      have a := v.adj d
      rw [e,l,eb] at a
      exact mem_nbr a
    have eq : qblock y = qblock z := by rw [← v.quo,e,l,eb,w.quo]
    exact mem_product.mpr ⟨mem_singleton.mpr (v.grp.symm.trans (congrArg orb l)),
      mem_product.mpr ⟨m false,mem_product.mpr ⟨m true,mem_singleton.mpr eq⟩⟩⟩
  refine (card_le_card sub).trans ?_
  simp only [R,card_product,card_singleton,mul_one,one_mul]
  exact Nat.mul_le_mul (nbr_card _) (nbr_card _)

variable {P : Finset ℤ} {μ : ℤ → ℝ}
structure Pot (n : ℕ) (T : ℤ → α) (P : Finset ℤ) (μ : ℤ → ℝ) (d : Bool) where
  J : ℕ → Finset ℤ
  wt : ℕ → ℤ → ℝ
  nn : ∀ i a, 0 ≤ wt i a
  total : ∀ i, ∑ a ∈ J i, wt i a = mass P μ
  pos : ∀ i, ∀ p ∈ P, 0 < zpot T (off d) id J wt i p
  master : ∀ i a, ∑ p ∈ P.filter (fun p => InW T (off d (2^i)) (id (2^i)) (64*2^i) p a),
        μ p / zpot T (off d) id J wt i p ≤ 1
  tele : ∀ N : ℕ, ∑ i ∈ range N, ∑ p ∈ P,
          μ p * max 0 (Real.logb 2 (zpot T (off d) id J wt i p / zpot T (off d) id J wt (i+7) p)) ≤
        400 * mass P μ * (Real.logb 2 (n + 2 : ℝ) + N)

def Pot.Z (B : Pot n T P μ d) := zpot T (off d) id B.J B.wt

lemma get_pot (M : Marked n T P μ) (d : Bool) : Nonempty (Pot n T P μ d) := by
  have hd : IsDirection (off d) id := by
    cases d
    · exact .inl fun _ => ⟨rfl,rfl⟩
    · exact .inr (.inl fun _ => ⟨rfl,rfl⟩)
  obtain ⟨J,w,q,r,s,m,t⟩ := pot_exists M hd
  exact ⟨⟨J,w,q,r,fun i p hp => (M.pos p hp).trans_le (s i p hp).1,m,t⟩⟩

variable {i : ℕ}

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

lemma events_bound {Y : Type} [Fintype Y] (v : Y → Key) (hv : Function.Injective v)
    (T : ℤ → α) (u k : ℕ) (d : Bool) (J : ℤ) :
    ((univ : Finset (↥(leaves T u) × Y)).filter
      (fun p => Event T u k d J p.1.val (v p.2))).card ≤ 16386 := by
  let F := (univ : Finset (↥(leaves T u) × Y)).filter
      (fun p => Event T u k d J p.1.val (v p.2))
  let l (p : ↥(leaves T u) × Y) := (p.1.val,v p.2)
  have inj : Function.Injective l := fun a b e => Prod.ext
    (Subtype.ext (congrArg Prod.fst e)) (hv (congrArg Prod.snd e))
  rw [← card_image_of_injective F inj]
  apply events_few (T:=T) (u:=u) (d:=d) (k:=k) J
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp hp).2

lemma weights {Y : Type} [Fintype Y] (v : Y → Key) (hv : Function.Injective v)
    (B : Pot n T P μ d) (i k : ℕ) :
    ∃ wt : ↥(leaves T (2^i)) → Y → ℝ, (∀ x y, 0 ≤ wt x y) ∧
      (∑ x, ∑ y, wt x y) ≤ 16386 * mass P μ ∧
      ∀ {x p} (w : Wit T (2^i) k x p), w.good d →
        ∀ y, v y = w.Y d → B.Z (i+7) p ≤ below wt (w.A d) y := by
  let u := 2^i
  let X := ↥(leaves T u)
  let cost (J : ℤ) (x : X) (y : Y) := if Event T u k d J x.val (v y) then B.wt (i+7) J else 0
  have nn (J : ℤ) (x : X) (y : Y) : 0 ≤ cost J x y := by
    unfold cost; split; exact B.nn _ _; exact le_rfl
  refine ⟨fun x y => ∑ J ∈ B.J (i+7), cost J x y,
    fun x y => sum_nonneg fun J _ => nn J x y,?_,?_⟩
  · rw [← Fintype.sum_prod_type' (fun x y => ∑ J ∈ B.J (i+7), cost J x y),sum_comm,
      ← B.total (i+7),mul_sum]
    apply sum_le_sum
    intro J _
    change ∑ p : X × Y, cost J p.1 p.2 ≤ _
    unfold cost
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast events_bound v hv T u k d J) (B.nn _ _)
  · intro x p w h y e
    rw [below,sum_comm,Pot.Z,zpot,sum_filter]
    apply sum_le_sum
    intro J _
    split
    · rename_i hv
      have hh : V T d (128*u) p J := by
        simpa [V,u,pow_add,mul_comm,mul_assoc,mul_left_comm] using hv
      obtain ⟨z,hz,he⟩ := big_window w h hh
      have h' := single_le_sum (s:=w.A d) (f:=fun z => cost J z y) (fun a _ => nn J a y) hz
      have eq : cost J z y = B.wt (i+7) J := if_pos (by rw [e]; exact he)
      exact eq.ge.trans h'
    · exact sum_nonneg fun z _ => nn J z y

end Attractor.RC
