import Attractor.Padding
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

abbrev Step := ℕ × ℕ
def scale (s : Step) : ℕ := 2^s.1
def len (s : Step) := (24+6*s.2)*scale s

lemma span_eq {T' : ℤ → α} {L : ℕ} (le : L ≤ n) (base : S T 24 = S T' 24)
    (h : ∀ s ∈ steps n, len s < L → S T (len s) = S T' (len s) →
      S T (len s+6*scale s) = S T' (len s+6*scale s)) :
    S T L = S T' L := by
  let ok (m : ℕ) := S T (min L m) = S T' (min L m)
  have up (i : ℕ) (hi : i < n) (a : ok (24*2^i)) : ok (24*2^(i+1)) := by
    have part (j : ℕ) (hj : j ≤ 4) : ok (len (i,j)) := by
      induction j with
      | zero => simpa [len,scale] using a
      | succ j ih =>
        specialize ih (by omega)
        have e : len (i,j+1) = len (i,j) + 6*scale (i,j) := by simp only [len,scale]; ring
        unfold ok at *
        rw [e]
        rcases le_or_gt L (len (i,j)) with l|l
        · rw [min_eq_left l] at ih
          rw [min_eq_left (by omega)]; exact ih
        rw [min_eq_right l.le] at ih
        exact S_mono (min_le_right _ _) (h (i,j)
          (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr (by omega)⟩,l.trans_le le⟩) l ih)
    rw [show 24*2^(i+1) = len (i,4) by simp only [len,scale]; ring]
    exact part 4 le_rfl
  have all (i : ℕ) (hi : i ≤ n) : ok (24*2^i) := by
    induction i with
    | zero => simpa [ok] using S_mono (min_le_right L 24) base
    | succ i ih => exact up i hi (ih (by omega))
  have a := all n le_rfl
  have b : n < 2^n := Nat.lt_two_pow_self
  unfold ok at a
  rwa [min_eq_left (by omega)] at a

abbrev Code (α : Type) := ℕ → ℕ → (ℤ → α) → List Bool
def Reads (n : ℕ) (code : Code α) : Prop :=
  ∀ (u m : ℕ) (T T' : ℤ → α) (s s' : List Bool), Padded n T → Padded n T' → 0 < u →
    24*u ≤ m → m ≤ 42*u → S T m = S T' m → code u m T ++ s = code u m T' ++ s' →
    s = s' ∧ (∀ a, RunWindow T u m a → W T a (m+6*u) ∈ S T' (m+6*u)) ∧
      (∀ a, RunWindow T' u m a → W T' a (m+6*u) ∈ S T (m+6*u))

def chunk (code : Code α) (σ : Orders n α) (T : ℤ → α) (s : Step) :=
  code (scale s) (len s) T ++ codeC σ T (scale s) (len s)
lemma read_chunk {code : Code α} (read : Reads n code) (σ : Orders n α) {T' : ℤ → α}
    (hT : Padded n T) (hT' : Padded n T') {s : Step} (hs : s ∈ steps n)
    (e : S T (len s) = S T' (len s)) {b b' : List Bool}
    (w : chunk code σ T s ++ b = chunk code σ T' s ++ b') :
    b = b' ∧ S T (len s+6*scale s) = S T' (len s+6*scale s) := by
  obtain ⟨hs,z⟩ := mem_filter.mp hs
  change len s < n at z
  have j := mem_range.mp (mem_product.mp hs).2
  have hu : 0 < scale s := by unfold scale; positivity
  have l : 24*scale s ≤ len s := Nat.mul_le_mul_right _ (by omega)
  have r : len s ≤ 42*scale s := Nat.mul_le_mul_right _ (by omega)
  unfold chunk at w
  rw [List.append_assoc,List.append_assoc] at w
  obtain ⟨w,a,c⟩ := read _ _ _ _ _ _ hT hT' hu l r e w
  obtain ⟨b,hc,hr⟩ := codeC_parse hu (by omega) (by omega) e w
  refine ⟨b,Set.Subset.antisymm (step_subset hu l hr a) (step_subset (σ:=σ) hu l ?_ c)⟩
  intro U hU
  exact (hr U (hc.symm ▸ hU)).symm

lemma chain {code : Code α} (read : Reads n code) (σ : Orders n α)
    (F : Finset Step) (sub : F ⊆ steps n) :
    ∃ f : (ℤ → α) → List Bool,
      (∀ T, (f T).length = ∑ s ∈ F, (chunk code σ T s).length) ∧
      ∀ T T', Padded n T → Padded n T' → S T 24 = S T' 24 →
      (∀ s ∈ steps n, s ∉ F → S T (len s) = S T' (len s) →
        S T (len s+6*scale s) = S T' (len s+6*scale s)) →
      f T = f T' → S T n = S T' n := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => [],by simp,fun _ _ _ _ h step _ =>
        span_eq le_rfl h fun s hs _ => step s hs (notMem_empty _)⟩
    obtain ⟨s,hs,minimal⟩ := F.exists_min_image len ne
    have sn := sub hs
    obtain ⟨g,length,parse⟩ := ih (F.erase s) (erase_ssubset hs) ((erase_subset _ _).trans sub)
    refine ⟨fun T => chunk code σ T s ++ g T,?_,?_⟩
    · intro T
      rw [List.length_append,length,add_sum_erase F (fun t => (chunk code σ T t).length) hs]
    intro T T' p q e prev bits
    have lt : len s < n := (mem_filter.mp sn).2
    have known : S T (len s) = S T' (len s) :=
      span_eq lt.le e fun r hr l => prev r hr fun hr' => l.not_ge (minimal r hr')
    obtain ⟨rest,eq⟩ := read_chunk read σ p q sn known bits
    refine parse T T' p q e ?_ rest
    intro r hr hn
    by_cases a : r = s
    · subst r; exact fun _ => eq
    exact prev r hr fun hh => hn (mem_erase.mpr ⟨a,hh⟩)

lemma bodies {code : Code α} (read : Reads n code) :
    ∃ f : Orders n α → (ℤ → α) → List Bool,
      (∀ σ T, ((f σ T).length : ℝ) =
        (∑ s ∈ steps n, ((code (scale s) (len s) T).length : ℝ)) +
        ∑ s ∈ steps n, ((codeC σ T (scale s) (len s)).length : ℝ)) ∧
      ∀ σ T T', Padded n T → Padded n T' → S T 24 = S T' 24 →
      f σ T = f σ T' → S T n = S T' n := by
  choose f length parse using fun σ => chain read σ (steps n) (Subset.refl _)
  refine ⟨f,?_,fun σ T T' p q e => parse σ T T' p q e (fun _ h g => absurd h g)⟩
  intro σ T
  rw [length]
  simp only [chunk,List.length_append,Nat.cast_sum,Nat.cast_add,sum_add_distrib]
end Attractor.CC
