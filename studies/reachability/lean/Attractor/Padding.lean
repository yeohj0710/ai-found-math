import Attractor.CenterWindow
import Attractor.Statement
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

abbrev Text (n : ℕ) := Fin n → Fin n
abbrev Letter (n : ℕ) := Fin (n+1)

def pad (s : Text n) (x : ℤ) : Letter n :=
  if hx : 0 ≤ x ∧ x < n then (s ⟨x.toNat,by omega⟩).succ else 0
def pos (i : Fin n) : ℤ := i.val
lemma pos_inj : Function.Injective (pos (n:=n)) := by
  intro i j h; apply Fin.ext; unfold pos at h; omega
lemma pad_in (s : Text n) (i : Fin n) : pad s (pos i) = (s i).succ := by
  simp [pad,pos,i.isLt]
lemma padded (s : Text n) : Padded n (pad s) where
  out x h := dif_neg (by omega)
  ins x h h' := by rw [pad,dif_pos ⟨by omega,by omega⟩]; exact Fin.succ_ne_zero _

lemma pad_eq {s t : Text n} (hn : 0 < n) (h : S (pad s) n = S (pad t) n) : s = t := by
  obtain ⟨b,hb⟩ : W (pad s) 0 n ∈ S (pad t) n := h ▸ ⟨0,rfl⟩
  have e := W_eq_iff.mp hb
  have bound (i : ℕ) (hi : i < n) : 0 ≤ b+i ∧ b+i < n := by
    by_contra h
    have q := (e i hi).symm.trans ((padded t).out _ (by omega))
    rw [zero_add] at q
    exact (padded s).ins i (by omega) hi q
  have := bound 0 hn
  have := bound (n-1) (by omega)
  have q : b = 0 := by omega
  subst b
  funext i
  have f := e i i.isLt
  rw [zero_add] at f
  exact Fin.succ_injective _ ((pad_in s i).symm.trans (f.symm.trans (pad_in t i)))

lemma frac_pos {s : Text n} {g : Fin n → ℝ} (hn : 0 < n) (h : IsFractional s g) :
    1 ≤ ∑ i, g i :=
  (h.2 0 n hn (by omega)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => h.1 i)

lemma extend {s : Text n} {g : Fin n → ℝ} (hn : 0 < n) (h : IsFractional s g) :
    ∃ P μ, Marked n (pad s) P μ ∧ mass P μ ≤ 3 * ∑ i, g i := by
  let μ (x : ℤ) := if hx : 0 ≤ x ∧ x < n then g ⟨x.toNat,by omega⟩ else 1
  let F := univ.image (pos (n:=n))
  let P := insert (-1) (insert (n:ℤ) F)
  have inn (i : Fin n) : μ (pos i) = g i := by simp [μ,pos,i.isLt]
  have nn (x) : 0 ≤ μ x := by unfold μ; split; exact h.1 _; norm_num
  have rg (x) (hx : x ∈ P) : -1 ≤ x ∧ x ≤ n := by
    simp only [P,F,mem_insert,mem_image,pos] at hx
    rcases hx with rfl|rfl|⟨i,_,rfl⟩ <;> omega
  have total : ∑ x ∈ P, μ x ≤ 3 * ∑ i, g i := by
    have e : (n:ℤ) ∉ F := by
      intro hn
      obtain ⟨i,_,e⟩ := mem_image.mp hn
      unfold pos at e; omega
    have e' : (-1:ℤ) ∉ insert (n:ℤ) F := by
      simp [F,pos]
    have g1 := frac_pos hn h
    unfold P F
    rw [sum_insert e',sum_insert e,sum_image pos_inj.injOn]
    simp only [inn,show μ (-1) = 1 by simp [μ],show μ n = 1 by simp [μ]]
    linarith
  let Q := P.filter fun x => 0 < μ x
  refine ⟨Q,μ,⟨padded s,hn,fun x hx => rg _ (mem_filter.mp hx).1,
    fun x hx => (mem_filter.mp hx).2,?_⟩,
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => nn p)).trans total⟩
  intro a l hl
  let R (x : ℤ) := ∃ c : ℤ, W (pad s) c l = W (pad s) a l ∧ c ≤ x ∧ x < c+l
  have edge (x : ℤ) (hx : x ∈ P) (hx' : μ x = 1) (hr : R x) :
      1 ≤ ∑ p ∈ Q.filter R, μ p := by
    refine hx'.ge.trans (single_le_sum (fun p _ => nn p) ?_)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by rw [hx']; norm_num⟩,hr⟩
  by_cases neg : a < 0
  · apply edge (-1) (by simp [P]) (by simp [μ])
    by_cases e : -1 < a+l
    · exact ⟨a,rfl,by omega,e⟩
    refine ⟨-l, W_eq_iff.mpr ?_,by omega,by omega⟩
    intro i hi
    exact ((padded s).out _ (by omega)).trans ((padded s).out _ (by omega)).symm
  by_cases hi : n < a+l
  · apply edge n (by simp [P]) (by simp [μ])
    by_cases e : a ≤ n
    · exact ⟨a,rfl,e,hi⟩
    refine ⟨n,W_eq_iff.mpr ?_,by omega,by omega⟩
    intro i hi
    exact ((padded s).out _ (by omega)).trans ((padded s).out _ (by omega)).symm
  let C := univ.filter fun i => Covers s a.toNat l i
  have sub : C.image pos ⊆ P.filter R := by
    intro x hx
    obtain ⟨i,hc,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,h1,h2,cp⟩ := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))),
      b,W_eq_iff.mpr ?_,by unfold pos; omega,by unfold pos; omega⟩
    intro t ht
    have e := cp t ht (by omega) (by omega)
    have w := congrArg Fin.succ e
    rw [← pad_in,← pad_in] at w
    unfold pos at w
    push_cast at w
    rw [show (a.toNat:ℤ) = a by omega] at w
    exact w.symm
  have eq : ∑ p ∈ Q.filter R, μ p = ∑ p ∈ P.filter R, μ p := by
    refine sum_subset (filter_subset_filter _ (filter_subset _ _)) ?_
    intro p hp hq
    exact le_antisymm (le_of_not_gt fun e => hq (mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,e⟩,(mem_filter.mp hp).2⟩)) (nn p)
  rw [eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub fun p _ _ => nn p)
  rw [sum_image pos_inj.injOn]
  simp only [inn]
  exact h.2 a.toNat l hl (by omega)

def spec (T : ℤ → α) := (allWords α 24).filter (fun w => w ∈ S T 24)
lemma spec_eq (T : ℤ → α) : ↑(spec T) = S T 24 := by
  ext w
  simp only [mem_coe,spec,mem_filter,mem_allWords,and_iff_right_iff_imp]
  rintro ⟨a,rfl⟩; simp

lemma spec_size (M : Marked n T P μ) : ((spec T).card : ℝ) ≤ 24 * mass P μ := by
  let R (p : ℤ) := (Icc (p-23) p).image fun a => W T a 24
  refine (card_mass M _ R ?_).trans ?_
  · intro w hw
    obtain ⟨a,rfl⟩ := (mem_filter.mp hw).2
    exact ⟨a,24,by omega,fun c e p h1 h2 => mem_image.mpr ⟨c,mem_Icc.mpr ⟨by omega,h1⟩,e⟩⟩
  · rw [mass,mul_comm,sum_mul]
    apply sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_left _ (M.pos _ hp).le
    have r : (R p).card ≤ 24 := card_image_le.trans (by rw [Int.card_Icc]; omega)
    exact_mod_cast r
end Attractor.CC
