import Attractor.Select
open Finset Classical
noncomputable section
namespace Attractor.CC

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α]
variable {T : ℤ → α} {K n u m k i j : ℕ} {σ : Equiv.Perm (Key K α)}
variable {a b p t : ℤ} {d : Bool} {P : Finset ℤ} {μ : ℤ → ℝ}
set_option maxHeartbeats 1600000

def win (u : ℕ) (a : ℤ) := Icc a (a + 8192*u)
def pool (σ : Equiv.Perm (Key K α)) (T : ℤ → α) (u : ℕ) (a : ℤ) :=
  (win u a).filter (Cent σ T u)

lemma pack (hu : 0 < u) (F : Finset ℤ) (sub : F ⊆ win u a)
    (sep : ∀ x ∈ F, ∀ y ∈ F, x < y → x + u ≤ y) : F.card ≤ 8193 := by
  let I (x : ℤ) := Ico x (x+u)
  have dis : Set.PairwiseDisjoint (↑F) I := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨l,r⟩ := mem_Ico.mp hz
    obtain ⟨l',r'⟩ := mem_Ico.mp hw
    rcases lt_or_gt_of_ne ne with e|e
    · have := sep x hx y hy e; omega
    · have := sep y hy x hx e; omega
  have s : F.biUnion I ⊆ Ico a (a+8193*u) := by
    intro z hz
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hz
    obtain ⟨l,r⟩ := mem_Icc.mp (sub hx)
    obtain ⟨l',r'⟩ := mem_Ico.mp h
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have h := card_le_card s
  rw [card_biUnion dis,Int.card_Ico] at h
  simp [I,Int.card_Ico] at h
  exact Nat.le_of_mul_le_mul_right (by exact_mod_cast h : F.card*u ≤ 8193*u) hu

lemma bridge (l : Short T u a) (r : Short T u b) (ab : a ≤ b) (ba : b ≤ a+2*u)
    (ht : a ≤ t) (ht' : t ≤ b) : Short T u t := by
  obtain ⟨v,f,hv,vle,hf,h⟩ := l.template
  obtain ⟨w,g,hw,wle,hg,h'⟩ := r.template
  have e : f = g := overlap_rule hv hw hf hg b fun x l r =>
    (h x (by omega) (by omega)).symm.trans (h' x l (by omega))
  subst g
  have H (x) (l : t ≤ x) (r : x < t+4*u) : T x = f x := by
    by_cases z : x < a+4*u
    · exact h x (by omega) z
    exact h' x (by omega) (by omega)
  exact ⟨v,hv,vle,fun x l r => by rw [H x l (by omega),H (x+v) (by omega) r,hf x]⟩

lemma transitions (T : ℤ → α) (hu : 0 < u) (a : ℤ) :
    ((win u a).filter fun j => Trans T u (j-2*u)).card ≤ 16386 := by
  let F := (win u a).filter fun j => Trans T u (j-2*u)
  let R (x : ℤ) := Short T u (x-2*u)
  have eq := card_filter_add_card_filter_not (s:=F) R
  have l : (F.filter R).card ≤ 8193 := by
    apply pack hu _ ((filter_subset _ _).trans (filter_subset _ _))
    intro x hx y hy hxy
    obtain ⟨-,rx⟩ := mem_filter.mp hx
    obtain ⟨hy,ry⟩ := mem_filter.mp hy
    by_contra! bad
    exact (mem_filter.mp hy).2 (iff_of_true (bridge rx ry (by omega) (by omega) (by omega) (by omega)) ry)
  have r : (F.filter fun x => ¬ R x).card ≤ 8193 := by
    apply pack hu _ ((filter_subset _ _).trans (filter_subset _ _))
    intro x hx y hy hxy
    obtain ⟨hx,rx⟩ := mem_filter.mp hx
    obtain ⟨hy,ry⟩ := mem_filter.mp hy
    have sx := of_not_not fun z => (mem_filter.mp hx).2 (iff_of_false z rx)
    have sy := of_not_not fun z => (mem_filter.mp hy).2 (iff_of_false z ry)
    by_contra! bad
    exact rx (bridge sx sy (by omega) (by omega) (by omega) (by omega))
  change F.card ≤ _
  omega

lemma separated (h : ¬Short T u a) (e : W T a (4*u) = W T b (4*u)) (lt : a < b) :
    a + u ≤ b := by
  by_contra! bad
  exact h ⟨b-a,by omega,by omega,fun x l r => W_eq_iff_int.mp e x l (by omega)⟩

lemma patch_few (hu : 0 < u) (F : Finset ℤ) (sub : F ⊆ pool σ T u a)
    (eq : ∀ x ∈ F, ∀ y ∈ F, W T (x-2*u) (4*u) = W T (y-2*u) (4*u)) : F.card ≤ 25000 := by
  let R (x : ℤ) := Trans T u (x-2*u)
  have l : (F.filter R).card ≤ 16386 :=
    (card_le_card (filter_subset_filter R (sub.trans (filter_subset _ _)))).trans (transitions T hu a)
  have r : (F.filter fun x => ¬R x).card ≤ 8193 := by
    apply pack hu _ ((filter_subset _ _).trans (sub.trans (filter_subset _ _)))
    intro x hx y hy hxy
    obtain ⟨hx,nx⟩ := mem_filter.mp hx
    have ns : ¬Short T u (x-2*u) := by
      rcases (mem_filter.mp (sub hx)).2 with h|h|h
      · exact absurd h nx
      · exact (h _ (by omega) (by omega)).1
      · exact (h _ (by omega) (by omega)).1
    have := separated ns (eq _ hx _ (mem_filter.mp hy).1) (by omega)
    omega
  have := card_filter_add_card_filter_not (s:=F) R
  omega

abbrev Orders (K : ℕ) (α : Type) := Equiv.Perm (Key K α)
lemma wins_count (T : ℤ → α) (hK : 4*u ≤ K) (ht : a ≤ t) (ht' : t < b) (len : b = a+u) :
    u * (univ.filter fun σ : Orders K α => Wins σ T u t a b).card ≤ Fintype.card (Orders K α) := by
  let F := univ.filter fun σ : Orders K α => Wins σ T u t a b
  change u * F.card ≤ _
  rcases F.eq_empty_or_nonempty with e|⟨σ,hσ⟩
  · simp [e]
  let J := Ico a b
  let S := J.image (key K T u)
  have sep (x) (hx : x ∈ J) (y) (hy : y ∈ J) (e : key K T u x = key K T u y) : y ≤ x := by
    obtain ⟨l,r⟩ := mem_Ico.mp hx
    obtain ⟨l',r'⟩ := mem_Ico.mp hy
    by_contra! lt
    have := separated ((mem_filter.mp hσ).2 x l r).1 (W_eq_iff.mpr ((key_eq_iff hK).mp e)) lt
    omega
  have card : S.card = u := by
    unfold S
    rw [card_image_of_injOn (fun x hx y hy e => le_antisymm (sep y hy x hx e.symm) (sep x hx y hy e))]
    unfold J
    rw [Int.card_Ico]; omega
  have h := first_prob S (mem_image_of_mem (key K T u) (show t ∈ J from mem_Ico.mpr ⟨ht,ht'⟩))
  rw [card] at h
  refine le_trans (Nat.mul_le_mul_left _ ?_) h.le
  apply card_le_card
  intro τ hτ
  refine mem_filter.mpr ⟨mem_univ _,fun v hv => ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact ((mem_filter.mp hτ).2 x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2).2

lemma density (T : ℤ → α) (hu : 0 < u) (hK : 4*u ≤ K) (a : ℤ) :
    ∑ σ : Orders K α, ((pool σ T u a).card : ℝ) ≤ 40000 * Fintype.card (Orders K α) := by
  let N := Fintype.card (Orders K α)
  let R (x : ℤ) := Trans T u (x-2*u)
  have one (x : ℤ) :
      u * (univ.filter fun σ : Orders K α => Cent σ T u x).card ≤
        (if R x then u*N else 0) + (N+N) := by
    by_cases h : R x
    · rw [ite_eq_left h]
      exact (Nat.mul_le_mul_left _ (card_le_univ _)).trans (Nat.le_add_right _ _)
    rw [ite_eq_right h,zero_add]
    have l := wins_count T hK (a:=x-2*u) (b:=x-u) (t:=x-2*u) le_rfl (by omega) (by omega)
    have r := wins_count T hK (a:=x-3*u+1) (b:=x-2*u+1) (t:=x-2*u) (by omega) (by omega) (by omega)
    refine le_trans ?_ (Nat.add_le_add l r)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro σ hσ
    exact mem_union.mpr (((mem_filter.mp hσ).2.resolve_left h).imp
      (fun z => mem_filter.mpr ⟨mem_univ _,z⟩) (fun z => mem_filter.mpr ⟨mem_univ _,z⟩))
  have h : ∑ σ : Orders K α, (pool σ T u a).card ≤ 40000*N := by
    apply Nat.le_of_mul_le_mul_left _ hu
    have e : ∑ σ : Orders K α, (pool σ T u a).card =
        ∑ x ∈ win u a, (univ.filter fun σ : Orders K α => Cent σ T u x).card := by
      simp only [pool, card_filter]
      rw [sum_comm]
    rw [e,mul_sum]
    refine (sum_le_sum (fun x _ => one x)).trans ?_
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    have c : (win u a).card ≤ 8193*u := by unfold win; rw [Int.card_Icc]; omega
    refine (Nat.add_le_add (Nat.mul_le_mul_right _ (transitions T hu a)) (Nat.mul_le_mul_right _ c)).trans ?_
    change 16386 * (u*N) + 8193*u*(N+N) ≤ _
    nlinarith
  exact_mod_cast h
end Attractor.CC
