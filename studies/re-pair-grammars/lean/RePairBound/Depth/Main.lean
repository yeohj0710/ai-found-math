import RePairBound.Depth.Balance
import RePairBound.Overlap.Main

/-! The bounds of paper 4 for any grammar, with no condition on its depth and no cited theorem. -/

open Finset
set_option linter.all false
namespace RP.Bal
/-- the grammar with one rule -/
def one {α : Type*} (s : List α) : Grammar α where
  V := Unit
  fin := inferInstance
  rhs := fun _ => s.map Sum.inl
  rk := fun _ => 0
  acyclic := fun v u h => by simp at h
  start := ()
lemma one_exp {α : Type*} (s : List α) : (one s).exp (one s).start = s := by
  rw [Grammar.exp_eq]; show (s.map Sum.inl).flatMap _ = s
  rw [List.flatMap_map]; exact (List.flatMap_congr (g := fun a => [a]) fun _ _ => rfl).trans (by simp)
lemma one_size {α : Type*} (s : List α) : (one s).size = s.length := by
  show ∑ _ : Unit, (s.map Sum.inl).length = _; simp
/-- a grammar at most twelve times as large, with small depth -/
theorem shallow {α : Type*} {s : List α} (s0 : s ≠ []) (g : Grammar α) (hg : g.exp g.start = s) :
    ∃ g' : Grammar α, g'.exp g'.start = s ∧ g'.size ≤ 12 * g.size ∧ ∀ v, g'.rk v < 4 * (Nat.log 2 s.length + 6)^2 := by
  by_cases c : g.size ≤ s.length
  · obtain ⟨h1, h2, h3⟩ := balance (g := g) (by rw [hg]; exact s0)
    refine ⟨bal g, h1.trans hg, h2, fun v => (h3 v).trans_le ?_⟩
    rw [hg]
    have a := Nat.log_mono_right (b := 2) c
    have b : Nat.log 2 (s.length + 1) ≤ Nat.log 2 s.length + 1 := by
      have p := List.length_pos_iff.2 s0
      rw [← Nat.log_mul_base (by norm_num) (by omega)]; exact Nat.log_mono_right (by omega)
    calc _ ≤ (2 * Nat.log 2 s.length + 6) * (2 * (Nat.log 2 s.length + 1) + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by nlinarith
  · push Not at c
    refine ⟨one s, one_exp s, by rw [one_size]; omega, fun v => ?_⟩
    show 0 < _; positivity
/-- **Re-Pair within `n^(1/3)` up to logarithms.** No condition on the grammar `g` and no cited theorem. -/
theorem re_pair_third {α : Type*} [DecidableEq α] {s : List α} (s0 : s ≠ []) (g : Grammar α) (hg : g.exp g.start = s) {t : ℕ} {T : List (α ⊕ ℕ)} (hr : RePair s t T) (stop : ∀ u v, cnt u v T ≤ 1) :
    ((2 * t + T.length : ℕ) : ℝ) ≤ 13000000 * g.size * (s.length : ℝ)^(1/3:ℝ) * (Nat.log 2 s.length + 6 : ℝ)^(11/3:ℝ) := by
  obtain ⟨g', h1, h2, h3⟩ := shallow s0 g hg
  refine (RP.re_pair_third s0 g' h1 hr stop h3).trans ?_
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Nat.log 2 s.length + 6 := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have e : ((4 * (Nat.log 2 s.length + 6)^2 : ℕ) : ℝ) = 4 * L^(2:ℝ) := by rw [hL]; push_cast; rw [Real.rpow_two]
  have q : (4:ℝ)^(2/3:ℝ) ≤ 2.6 := by
    have : (4:ℝ)^(2/3:ℝ) = (16:ℝ)^(1/3:ℝ) := by rw [show (16:ℝ) = 4^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]
    calc (16:ℝ)^(1/3:ℝ) ≤ ((2.6:ℝ)^(3:ℝ))^(1/3:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2.6 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have g1 : (g'.size : ℝ) ≤ 12 * g.size := by exact_mod_cast h2
  rw [e, ← hL, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul L0.le]
  have l : L^(11/3:ℝ) = L^(7/3:ℝ) * L^(2*(2/3):ℝ) := by rw [← Real.rpow_add L0]; norm_num
  rw [l]
  have n0 : 0 ≤ (s.length : ℝ)^(1/3:ℝ) := by positivity
  have a0 : 0 ≤ L^(7/3:ℝ) := by positivity
  have b0 : 0 ≤ L^(2*(2/3):ℝ) := by positivity
  calc _ ≤ 416201 * (12 * g.size) * (s.length : ℝ)^(1/3:ℝ) * L^(7/3:ℝ) * (2.6 * L^(2*(2/3):ℝ)) := by gcongr
    _ = 12985471.2 * ((g.size:ℝ) * (s.length : ℝ)^(1/3:ℝ) * (L^(7/3:ℝ) * L^(2*(2/3):ℝ))) := by ring
    _ ≤ 13000000 * ((g.size:ℝ) * (s.length : ℝ)^(1/3:ℝ) * (L^(7/3:ℝ) * L^(2*(2/3):ℝ))) := by
      refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring
lemma free {X C n G G' : ℝ} {l a e k : ℕ} (n0 : 0 ≤ n) (G0 : 0 ≤ G') (h : G' ≤ 12 * G) (H : X ≤ C * n * G'^a * (l + 6 : ℝ)^e * ((4 * (l + 6)^2 : ℕ) : ℝ)^k) :
    X ≤ (|C| * 12^a * 4^k) * n * G^a * (l + 6 : ℝ)^(e + 2*k) := by
  have l0 : (0:ℝ) ≤ l := by positivity
  refine H.trans ?_
  calc _ ≤ |C| * n * (12 * G)^a * (l + 6 : ℝ)^e * ((4 * (l + 6)^2 : ℕ) : ℝ)^k := by
        gcongr; exact le_abs_self C
    _ = _ := by push_cast; rw [mul_pow, mul_pow, ← pow_mul, pow_add]; ring
/-- the bounds for every power `k`, for any grammar -/
theorem re_pair_all (k : ℕ) : ∃ C : ℝ, ∀ (α : Type) [DecidableEq α] (s : List α) (_ : s ≠ []) (g : Grammar α) (_ : g.exp g.start = s) (t : ℕ) (T : List (α ⊕ ℕ)) (_ : RePair s t T) (_ : ∀ u v, cnt u v T ≤ 1),
    ((2 * t + T.length : ℕ) : ℝ)^(k+1) ≤ C * s.length * g.size^(k*(k+1)/2) * (Nat.log 2 s.length + 6 : ℝ)^(k*(k+5)/2 + 2*k) := by
  obtain ⟨C, hC⟩ := RP.re_pair_all k
  refine ⟨|C| * 12^(k*(k+1)/2) * 4^k, fun α _ s s0 g hg t T hr stop => ?_⟩
  obtain ⟨g', h1, h2, h3⟩ := shallow s0 g hg
  exact free (by positivity) (by positivity) (by exact_mod_cast h2) (hC α s s0 g' h1 t T hr stop _ h3)
/-- the same when occurrences are counted with overlaps -/
theorem re_pair_overlap (k : ℕ) : ∃ C : ℝ, ∀ (α : Type) [DecidableEq α] (s : List α) (_ : s ≠ []) (g : Grammar α) (_ : g.exp g.start = s) (t : ℕ) (T : List (α ⊕ ℕ)) (_ : Ov.RePair s t T) (_ : ∀ u v, cnt u v T ≤ 1),
    ((2 * t + T.length : ℕ) : ℝ)^(k+1) ≤ C * s.length * g.size^(k*(k+1)/2) * (Nat.log 2 s.length + 6 : ℝ)^(k*(k+3) + 2*k) := by
  obtain ⟨C, hC⟩ := Ov.re_pair_overlap k
  refine ⟨|C| * 12^(k*(k+1)/2) * 4^k, fun α _ s s0 g hg t T hr stop => ?_⟩
  obtain ⟨g', h1, h2, h3⟩ := shallow s0 g hg
  exact free (by positivity) (by positivity) (by exact_mod_cast h2) (hC α s s0 g' h1 t T hr stop _ h3)
end RP.Bal
