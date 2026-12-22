import Attractor.RunsGeo
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}

variable [Zero α]

lemma pack {β : Type} (F : Finset β) (J : ℤ) (N K : ℕ)
    (can : β → ℤ → (ℤ → α) → Prop)
    (w : ∀ z ∈ F, ∃ s f, Edge T u d s f ∧ J ≤ s ∧ s ≤ J + N * (u:ℤ) ∧ can z s f)
    (few : ∀ s f, ((F.filter fun z => can z s f).card) ≤ K) :
    F.card ≤ (N+1)*K := by
  choose s f E lo hi ok using w
  let slot (z : F) := ((s z z.2 - J).toNat / (u+1))
  have bound (z : F) : slot z < N+1 := by
    have e := hi z z.2
    have e' : (s z z.2 - J).toNat ≤ N*u := by omega
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < u+1)).2 (by nlinarith)
  have one (i : ℕ) : ((univ : Finset F).filter fun z => slot z = i).card ≤ K := by
    let H := (univ : Finset F).filter fun z => slot z = i
    rcases H.eq_empty_or_nonempty with hh|⟨z,hz⟩
    · change H.card ≤ K
      simp [hh]
    apply le_trans _ (few (s z z.2) (f z z.2))
    refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
    intro y hy
    have same : slot y = slot z := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    have near (x : F) : (s x x.2-J).toNat = (u+1)*slot x + (s x x.2-J).toNat%(u+1) :=
      (Nat.div_add_mod _ _).symm
    have h1 := near y
    rw [same] at h1
    have h2 := near z
    have h3 := Nat.mod_lt (s y y.2-J).toNat (by omega : 0 < u+1)
    have h4 := Nat.mod_lt (s z z.2-J).toNat (by omega : 0 < u+1)
    have h5 := lo y y.2
    have h6 := lo z z.2
    obtain ⟨es,ef⟩ := (E y y.2).close (E z z.2) (by omega) (by omega)
    exact mem_filter.mpr ⟨y.2,es ▸ ef ▸ ok y y.2⟩
  have eq := card_eq_sum_card_fiberwise (s := (univ : Finset F)) (t := range (N+1))
    (f := slot) (fun x _ => mem_range.mpr (bound x))
  have hs := sum_le_sum (s := range (N+1)) (fun i _ => one i)
  rw [← eq] at hs
  simpa using hs

lemma edge_pack {β : Type} (F : Finset β) (J : ℤ) (N : ℕ) (v : ℤ → (ℤ → α) → β)
    (w : ∀ z ∈ F, ∃ s f, Edge T u d s f ∧ J ≤ s ∧ s ≤ J + N * (u:ℤ) ∧ z = v s f) :
    F.card ≤ N+1 := by
  rw [← mul_one (N+1)]
  apply pack F J N 1 (fun z s f => z = v s f) w
  intro s f
  exact card_le_one.mpr fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

lemma move_both (h : Edge T u d s f) (e : Copy T U (s-8*u) (s-8*u+m) t)
    (hm : 16*u ≤ m) :
    Edge U u d (s+t) (sh f (-t)) ∧ lab U u d (s+t) (sh f (-t)) = lab T u d s f := by
  have := h.pat.pos
  have := h.pat.le
  constructor
  · apply h.move
    intro i hi hj
    apply e <;> cases d <;> simp [loc] <;> omega
  · apply lab_move
    intro i hi hj
    apply e <;> cases d <;> simp [loc] <;> omega

def collect {β : Type} (p : β → Prop) :=
  if h : Set.Finite {x | p x} then h.toFinset else ∅

lemma collect_iff {β : Type} {p : β → Prop} {x : β}
    (h : Set.Finite {x | p x}) : x ∈ collect p ↔ p x := by simp [collect,h]

def hasLab (T : ℤ → α) (u : ℕ) (d : Bool) (x : Lab α) :=
  ∃ s f, Edge T u d s f ∧ x = lab T u d s f

variable [Fintype α] [LinearOrder α]
def labs (T : ℤ → α) (u : ℕ) (d : Bool) := collect (hasLab T u d)

lemma mem_labs {x : Lab α} : x ∈ labs T u d ↔ hasLab T u d x := by
  apply collect_iff
  obtain ⟨A,hA⟩ := reps_exist T (16*u)
  let F := fun (s : ℤ) => if h : ∃ f, Edge T u d s f then h.choose else 0
  apply ((A.image fun c => lab T u d (c+8*u) (F (c+8*u))).finite_toSet).subset
  rintro y ⟨s,f,h,rfl⟩
  obtain ⟨c,hc,hcopy⟩ := hA (s-8*u)
  have eq : W T c (16*u) = W T (s-8*u) (16*u) :=
    List.map_inj_left.mpr fun j hj => (hcopy j (List.mem_range.mp hj)).symm
  obtain ⟨l,r⟩ := move_both h (copyW eq) le_rfl
  rw [show s+(c-(s-8*u)) = c+8*u by ring] at l r
  have ex : ∃ g, Edge T u d (c+8*u) g := ⟨_,l⟩
  have hf : Edge T u d (c+8*u) (F (c+8*u)) := by simpa [F,ex] using ex.choose_spec
  exact mem_image.mpr ⟨c,hc,by rw [(hf.close l (by omega) (by omega)).2,r]⟩

lemma labs_eq (e : S T m = S U m) (hm : 16*u ≤ m) : labs T u d = labs U u d := by
  suffices ∀ (V Z : ℤ → α), S V m = S Z m → labs V u d ⊆ labs Z u d from
    Subset.antisymm (this T U e) (this U T e.symm)
  intro V Z eq x hx
  obtain ⟨s,f,h,rfl⟩ := mem_labs.mp hx
  have hh : W V (s-8*u) m ∈ S Z m := eq ▸ Set.mem_range_self _
  obtain ⟨c,hc⟩ := hh
  obtain ⟨l,r⟩ := move_both h (copyW hc) hm
  exact mem_labs.mpr ⟨_,_,l,r.symm⟩

variable {P : Finset ℤ} {μ : ℤ → ℝ}
lemma labs_card (M : Marked n T P μ) (hu : 0 < u) :
    ((labs T u d).card : ℝ) ≤ 17 * mass P μ := by
  let R (x : Lab α) (p : ℤ) := ∃ s f, Edge T u d s f ∧ p-8*u ≤ s ∧ s ≤ p-8*u+16*(u:ℤ) ∧
    x = lab T u d s f
  have one : ∀ x ∈ labs T u d, 1 ≤ ∑ p ∈ P.filter (R x), μ p := by
    intro x hx
    obtain ⟨s,f,h,rfl⟩ := mem_labs.mp hx
    refine (M.cov (s-8*u) (16*u) (by omega)).trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun p hp _ => (M.pos p (mem_filter.mp hp).1).le))
    intro p hp
    obtain ⟨hp,c,hc,h1,h2⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := move_both h (copyW hc) le_rfl
    exact mem_filter.mpr ⟨hp,_,_,l,by omega,by omega,r.symm⟩
  have few (p : ℤ) : ((labs T u d).filter fun x => R x p).card ≤ 17 := by
    let F := (labs T u d).filter fun x => R x p
    apply edge_pack (T:=T) (u:=u) (d:=d) F (p-8*u) 16 (lab T u d)
    intro x hx
    obtain ⟨s,f,h,l,r,e⟩ := (mem_filter.mp hx).2
    -- p lies strictly before the end of the covering interval
    exact ⟨s,f,h,l,by omega,e⟩
  calc
    _ = ∑ _x ∈ labs T u d, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ labs T u d, ∑ p ∈ P.filter (R x), μ p := sum_le_sum one
    _ = ∑ p ∈ P, ∑ _x ∈ (labs T u d).filter (fun x => R x p), μ p := by
      simp_rw [sum_filter]; exact sum_comm
    _ ≤ ∑ p ∈ P, 17 * μ p := sum_le_sum fun p hp => by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast few p) (M.pos p hp).le
    _ = _ := by rw [mass,mul_sum]

end Attractor.RC
