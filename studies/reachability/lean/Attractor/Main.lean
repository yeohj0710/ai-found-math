import Mathlib
import Attractor.Defs
import Attractor.Statement
import Attractor.CenterTotal
import Attractor.Header

open Finset Classical

namespace Attractor
namespace CC

variable {n : ℕ}

noncomputable def factor (C : ℝ) := 3 * (max 0 C + 15000000000001200)

/-- Bound the payload before we send the index. -/
lemma payload (hn : 0 < n) (C : ℝ) (code : Code (Letter n)) (read : Reads n code)
    (run : ∀ T P μ, Marked n T P μ →
      ∑ s ∈ steps n, ((code (scale s) (len s) T).length : ℝ) ≤
        C * mass P μ * Real.logb 2 (n+2)) :
    ∃ f : Orders n (Letter n) → Text n → List Bool,
      (∀ σ, Function.Injective (f σ)) ∧
      ∀ s g, IsFractional s g →
        ∑ σ, ((f σ s).length : ℝ) ≤
          factor C * (∑ p, g p) * Real.logb 2 (n+2) * Fintype.card (Orders n (Letter n)) := by
  obtain ⟨head,hparse,hlen⟩ := header n
  obtain ⟨body,blen,bparse⟩ := bodies read
  refine ⟨fun σ s => head (pad s) ++ body σ (pad s),?_,?_⟩
  · intro σ s t e
    obtain ⟨base,rest⟩ := hparse _ _ _ _ e
    exact pad_eq hn (bparse σ _ _ (padded s) (padded t) base rest)
  intro s g hg
  obtain ⟨P,μ,M,mg⟩ := extend hn hg
  let T := pad s
  let R := (Fintype.card (Orders n (Letter n)):ℝ)
  let L := Real.logb 2 ((n:ℝ)+2)
  have hl : 0 ≤ L := zero_le_one.trans (log_one n)
  have hr : 0 ≤ R := Nat.cast_nonneg _
  have hm : 0 ≤ mass P μ := zero_le_one.trans (mass_pos M).2
  have run' := (run T P μ M).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 0 C) hm) hl)
  have first : ((head T).length : ℝ) +
      (∑ t ∈ steps n, ((code (scale t) (len t) T).length : ℝ)) ≤
      (1200+max 0 C)*mass P μ*L := by
    rw [add_mul,add_mul]
    exact add_le_add (hlen _ _ _ M) run'
  have avg : ∑ σ : Orders n (Letter n), ∑ t ∈ steps n,
      ((codeC σ T (scale t) (len t)).length : ℝ) ≤ 15000000000000000 * mass P μ * L * R :=
    total_size M
  simp only [List.length_append,Nat.cast_add,blen,← add_assoc]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm]
  apply (add_le_add (mul_le_mul_of_nonneg_right first hr) avg).trans
  have nn : 0 ≤ max 0 C + 15000000000001200 := by positivity
  calc
    _ = (max 0 C + 15000000000001200) * mass P μ * L * R := by ring
    _ ≤ (max 0 C + 15000000000001200) * (3 * ∑ p, g p) * L * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left mg nn) hl) hr
    _ = _ := by unfold factor L R; ring

/-- Choose the order using one common finite list for every text of length n. -/
lemma compress {Ω : Type} [Fintype Ω] [Nonempty Ω] (hn : 0 < n) (D : ℝ)
    (f : Ω → Text n → List Bool) (inj : ∀ σ, Function.Injective (f σ))
    (avg : ∀ s g, IsFractional s g →
      ∑ σ, ((f σ s).length : ℝ) ≤ D * (∑ p, g p) * Real.logb 2 (n+2) * Fintype.card Ω) :
    ∃ enc : Text n → List Bool, Function.Injective enc ∧
      ∀ T g, IsFractional T g →
        ((enc T).length : ℝ) ≤ (4+2*D) * (∑ p, g p) * Real.logb 2 (n+2) := by
  obtain ⟨a,idx,good⟩ := choose_orders f D avg
  obtain ⟨bits,bi,bl⟩ := tag n
  refine ⟨fun s => bits (idx s) ++ f (a (idx s)) s,?_,?_⟩
  · intro s t e
    obtain ⟨l,r⟩ := List.append_inj e (by rw [bl,bl])
    rw [bi l] at r
    exact inj _ r
  intro s g hg
  rw [List.length_append,bl]
  push_cast
  have lo := mul_le_mul_of_nonneg_right (frac_pos hn hg) (zero_le_one.trans (log_one n))
  linarith only [good s g hg,width_le n,lo]

end CC

/-- Theorem 4.12 from the runs module -/
theorem sizeBound_of_runs (h : RunsModule) : SizeBound := by
  obtain ⟨C,h⟩ := h
  refine ⟨4 + 2 * CC.factor C,fun n hn => ?_⟩
  obtain ⟨code,read,run⟩ := h (CC.Letter n)
  obtain ⟨f,inj,avg⟩ := CC.payload hn C code (read n) (run n)
  exact CC.compress hn (CC.factor C) f inj avg

end Attractor
