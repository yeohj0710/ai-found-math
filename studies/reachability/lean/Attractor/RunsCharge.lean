import Attractor.RunsTouch
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T : ℤ → α} {u n m : ℕ} {d : Bool}
variable [Zero α] [LinearOrder α] [Fintype α]
variable {k j i N B : ℕ} {p : ℤ} {x : Cell α}
variable {P : Finset ℤ} {μ : ℤ → ℝ}

lemma charges (M : Marked n T P μ) (i j : ℕ) :
    ∃ (F : Finset (Pair α)) (l : Pair α → ℝ),
      (∀ z ∈ F, z.2 ∈ P ∧ 0 ≤ l z ∧ l z ≤ μ z.2 ∧ Nonempty (Wit T (2^i) (2^j) z.1 z.2)) ∧
      (∀ c, ∑ z ∈ F.filter (fun z => z.1 = c), l z ≤ 1) ∧
      (∑ z ∈ F, l z) = ((occupied T (2^i) j).card : ℝ) := by
  let D := occupied T (2^i) j
  let R (c : Cell α) (p : ℤ) := Nonempty (Wit T (2^i) (2^j) c p)
  let F := (D ×ˢ P).filter fun z => R z.1 z.2
  let tot (c : Cell α) := ∑ z ∈ F.filter (fun z => z.1 = c), μ z.2
  have large (c : Cell α) (hc : c ∈ D) : 1 ≤ tot c := by
    have eq : F.filter (fun z => z.1 = c) = (P.filter (R c)).image (Prod.mk c) := by
      ext ⟨y,p⟩
      simp only [F,mem_filter,mem_product,mem_image,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_,hp⟩,hr⟩,rfl⟩
        exact ⟨p,⟨hp,hr⟩,rfl,rfl⟩
      · rintro ⟨q,⟨hq,hr⟩,rfl,rfl⟩
        exact ⟨⟨⟨hc,hq⟩,hr⟩,rfl⟩
    unfold tot
    rw [eq,sum_image (by intro p _ q _ e; exact congrArg Prod.snd e)]
    exact witness_mass M hc
  let l (z : Pair α) := μ z.2 / tot z.1
  have hc (z : Pair α) (hz : z ∈ F) := (mem_product.mp (mem_filter.mp hz).1)
  have unit (c : Cell α) (h : c ∈ D) :
      ∑ z ∈ F.filter (fun z => z.1 = c), l z = 1 := by
    have hpos : 0 < tot c := lt_of_lt_of_le zero_lt_one (large _ h)
    calc
      _ = ∑ z ∈ F.filter (fun z => z.1 = c), μ z.2 / tot c := by
        apply sum_congr rfl
        intro z hz
        unfold l
        rw [(mem_filter.mp hz).2]
      _ = 1 := by rw [← sum_div]; exact div_self hpos.ne'
  refine ⟨F,l,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hd,hp⟩ := hc z hz
    have e := large _ hd
    have pos := M.pos _ hp
    exact ⟨hp,div_nonneg pos.le (by linarith),div_le_self pos.le e,(mem_filter.mp hz).2⟩
  · intro c
    by_cases h : c ∈ D
    · exact (unit c h).le
    have e : F.filter (fun z => z.1 = c) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hz',eq⟩ := mem_filter.mp hz
      exact h (eq ▸ (hc z hz').1)
    simp [e]
  · rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) (fun z hz => (hc z hz).1) l,
        sum_congr rfl unit]
    simp [D]

lemma cover_sum {β : Type} (F : Finset β) (l : β → ℝ)
    (A B C : β → Prop) [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (nn : ∀ z ∈ F, 0 ≤ l z) (all : ∀ z ∈ F, A z ∨ B z ∨ C z) :
    ∑ z ∈ F, l z ≤ (∑ z ∈ F.filter A, l z) + (∑ z ∈ F.filter B, l z) +
      ∑ z ∈ F.filter C, l z := by
  simp only [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  have h := nn z hz
  have m := all z hz
  split_ifs <;> first | linarith | tauto

def falls (H : Pot n T P μ d) (i j : ℕ) (p : ℤ) :=
  Q j * H.Z (i+7) p < H.Z i p

def fee (P : Finset ℤ) (μ : ℤ → ℝ) (r : ℤ → Prop) := ∑ p ∈ P.filter r, μ p

lemma per_level (M : Marked n T P μ) (H : Pot n T P μ false) (K : Pot n T P μ true)
    (i j : ℕ) :
    ((occupied T (2^i) j).card : ℝ) ≤
      600000 * mass P μ * decay j + 1296 * (fee P μ (falls H i j) +
      fee P μ (falls K i j) + fee P μ (specialAt T i j)) := by
  obtain ⟨F,l,v,cell,tot⟩ := charges M i j
  let A {d : Bool} (G : Pot n T P μ d) (z : Pair α) :=
    G.Z i z.2 ≤ Q j * G.Z (i+7) z.2 ∧ ∃ w : Wit T (2^i) (2^j) z.1 z.2, w.good d
  let R (p : ℤ) := falls H i j p ∨ falls K i j p ∨ specialAt T i j p
  let C (z : Pair α) := R z.2
  have nn : ∀ z ∈ F, 0 ≤ l z := fun z hz => (v z hz).2.1
  have cost {d : Bool} (G : Pot n T P μ d) :
      ∑ z ∈ F.filter (A G), l z ≤ 300000 * mass P μ * decay j := by
    let D := F.filter (A G)
    have ex (z : D) := (mem_filter.mp z.2).2.2
    choose w hw using ex
    apply level M G D l w
    · intro z
      have h := v _ (mem_filter.mp z.2).1
      exact ⟨h.1,h.2.2.1,hw z⟩
    · exact fun z hz => nn z (mem_filter.mp hz).1
    · intro c
      apply le_trans _ (cell c)
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨hz,hc⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1,hc⟩
      · exact fun z hz _ => nn z (mem_filter.mp hz).1
    · exact fun z hz => (mem_filter.mp hz).2.1
  have restcost : ∑ z ∈ F.filter C, l z ≤ 1296 * ∑ p ∈ P.filter R, μ p := by
    have h := fibre_bound (F.filter C) (P.filter R) Prod.snd l μ 1296
      (fun z hz => ⟨mem_filter.mpr ⟨(v _ (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩,
        (v _ (mem_filter.mp hz).1).2.2.1⟩)
      (fun p hp => (M.pos _ (mem_filter.mp hp).1).le)
      (fun p => pair_few (T:=T) (u:=2^i) (k:=2^j) _ p fun z hz =>
        ⟨(mem_filter.mp hz).2,(v _ (mem_filter.mp (mem_filter.mp hz).1).1).2.2.2⟩)
    norm_num at h
    exact h
  have rest : ∑ p ∈ P.filter R, μ p ≤ fee P μ (falls H i j) + fee P μ (falls K i j) +
      fee P μ (specialAt T i j) := by
    have h := cover_sum (P.filter R) μ (falls H i j) (falls K i j) (specialAt T i j)
      (fun p hp => (M.pos _ (mem_filter.mp hp).1).le) (fun p hp => (mem_filter.mp hp).2)
    have sub (r : ℤ → Prop) : ∑ p ∈ (P.filter R).filter r, μ p ≤ fee P μ r := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp,hr⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1,hr⟩
      · exact fun p hp _ => (M.pos _ (mem_filter.mp hp).1).le
    exact h.trans (add_le_add (add_le_add (sub _) (sub _)) (sub _))
  have all : ∀ z ∈ F, A H z ∨ A K z ∨ C z := by
    intro z hz
    obtain ⟨w⟩ := (v z hz).2.2.2
    by_cases r : R z.2
    · exact .inr (.inr r)
    rcases w.split with h|h|h
    · exact .inl ⟨le_of_not_gt (fun h => r (.inl h)),w,h⟩
    · exact .inr (.inl ⟨le_of_not_gt (fun h => r (.inr (.inl h))),w,h⟩)
    · exact False.elim (r (.inr (.inr ⟨z.1,w,h⟩)))
  rw [← tot]
  apply (cover_sum F l (A H) (A K) C nn all).trans
  linarith only [cost H,cost K,restcost,rest]

end Attractor.RC
