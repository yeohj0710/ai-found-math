import CyclicFeedback.Threshold

/-! The binary search with fixed offsets (section 3). -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
variable {V : Type*}
/-- Rounding of profiles `x j v` (nondecreasing in `j`) to labels, by a binary search with deterministic offsets. -/
theorem search (E : Finset (V × V)) (c l : V × V → ℝ) (x : ℕ → V → ℝ) {d : ℕ} (hd : 0 < d) (hc : ∀ e ∈ E, 0 ≤ c e) (hl : ∀ e ∈ E, 0 ≤ l e)
    (hs : ∀ e ∈ E, l e < 1/8) (hx : ∀ v, Monotone fun j => x j v) (hE : ∀ e ∈ E, ∀ j, x j e.2 ≤ x j e.1 + l e) :
    ∀ (h : ℕ) (lo hi : ℕ) (S : Set V), hi < lo + 2^h → (∀ v ∈ S, x lo v < 1/2 ∧ 1/2 ≤ x hi v) →
      ∃ R : V → ℕ, (∀ v ∈ S, lo < R v ∧ R v ≤ hi ∧ x (R v - 1) v ≤ 3/4 ∧ 1/4 ≤ x (R v) v) ∧
        ∑ e ∈ E, (if e.1 ∈ S ∧ e.2 ∈ S ∧ R e.2 < R e.1 then c e else 0) ≤
          8 * Real.log (d+1) * ∑ e ∈ E, if e.1 ∈ S ∧ e.2 ∈ S then c e * l e * (2 + 2 * h / d) else 0
  | 0, lo, hi, S, hh, hS => by
    have hS' : ∀ v, v ∉ S := by
      intro v hv
      obtain ⟨h1, h2⟩ := hS v hv
      have : x hi v ≤ x lo v := hx v (by simp at hh; omega)
      linarith
    exact ⟨fun _ => 0, fun v hv => absurd hv (hS' v), by simp [hS']⟩
  | h+1, lo, hi, S, hh, hS => by
    have hlog : 0 ≤ 8 * Real.log ((d:ℝ)+1) := mul_nonneg (by norm_num) (Real.log_nonneg (by have : (0:ℝ) ≤ d := Nat.cast_nonneg _; linarith))
    have hdr : (0:ℝ) < d := by exact_mod_cast hd
    obtain ⟨i, hi'⟩ : ∃ i, i = (lo + hi + 1) / 2 := ⟨_, rfl⟩
    -- arcs that may be cut by going left / right
    obtain ⟨a, a1, a2, a3⟩ := threshold (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S ∧ 1/2 < x (i-1) e.1) c l (fun e => x (i-1) e.1 - 1/2) hdr
      (fun e he => hc e (mem_filter.1 he).1) (fun e he => hl e (mem_filter.1 he).1)
    obtain ⟨b, b1, b2, b3⟩ := threshold (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S ∧ x i e.2 < 1/2) c l (fun e => 1/2 - x i e.2) hdr
      (fun e he => hc e (mem_filter.1 he).1) (fun e he => hl e (mem_filter.1 he).1)
    obtain ⟨L, hL⟩ : ∃ L : Set V, L = {v | v ∈ S ∧ 1/2 + a < x (i-1) v} := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : Set V, T = {v | v ∈ S ∧ x i v < 1/2 - b} := ⟨_, rfl⟩
    have mL : ∀ v, v ∈ L ↔ v ∈ S ∧ 1/2 + a < x (i-1) v := by intro v; rw [hL]; rfl
    have mT : ∀ v, v ∈ T ↔ v ∈ S ∧ x i v < 1/2 - b := by intro v; rw [hT]; rfl
    have xm : ∀ v, x (i-1) v ≤ x i v := fun v => hx v (Nat.sub_le _ _)
    have p2 : 2^(h+1) = 2 * 2^h := pow_succ' 2 h
    have p1 : 1 ≤ 2^h := Nat.one_le_two_pow
    have dis : ∀ v, v ∈ L → v ∉ T := by intro v h1 h2; have := ((mL v).1 h1).2; have := ((mT v).1 h2).2; have := xm v; linarith
    obtain ⟨R1, r1, r2⟩ := search E c l x hd hc hl hs hx hE h lo (i-1) L (by omega) (fun v hv => ⟨(hS v ((mL v).1 hv).1).1, by have := ((mL v).1 hv).2; linarith⟩)
    obtain ⟨R2, s1, s2⟩ := search E c l x hd hc hl hs hx hE h i hi T (by omega) (fun v hv => ⟨by have := ((mT v).1 hv).2; linarith, (hS v ((mT v).1 hv).1).2⟩)
    have lohi : ∀ v ∈ S, lo < hi := by
      intro v hv; by_contra hc'
      have := hx v (not_lt.1 hc'); have := hS v hv; simp only at *; linarith
    refine ⟨fun v => if v ∈ L then R1 v else if v ∈ T then R2 v else i, ?_, ?_⟩
    · intro v hv
      have hlh := lohi v hv
      simp only
      split_ifs with h1 h2
      · obtain ⟨u1, u2, u3⟩ := r1 v h1; exact ⟨u1, by omega, u3⟩
      · obtain ⟨u1, u2, u3⟩ := s1 v h2; exact ⟨by omega, u2, u3⟩
      · have n1 : x (i-1) v ≤ 1/2 + a := by by_contra hc'; exact h1 ((mL v).2 ⟨hv, not_le.1 hc'⟩)
        have n2 : 1/2 - b ≤ x i v := by by_contra hc'; exact h2 ((mT v).2 ⟨hv, not_le.1 hc'⟩)
        exact ⟨by omega, by omega, by linarith, by linarith⟩
    · rw [sum_filter] at a3 b3
      rw [sum_filter] at a3 b3
      have tot := add_le_add (add_le_add r2 s2) (add_le_add a3 b3)
      rw [← mul_add, ← mul_add, ← mul_add] at tot
      simp only [← sum_add_distrib] at tot
      refine le_trans (sum_le_sum fun e he => ?_) (tot.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun e he => ?_) hlog))
      · -- a reversed arc is counted
        have hce := hc e he; have hle := hl e he; have hse := hs e he
        have hE1 := hE e he (i-1); have hE2 := hE e he i
        have q1 : (0:ℝ) ≤ if e.1 ∈ L ∧ e.2 ∈ L ∧ R1 e.2 < R1 e.1 then c e else 0 := by split_ifs <;> linarith
        have q2 : (0:ℝ) ≤ if e.1 ∈ T ∧ e.2 ∈ T ∧ R2 e.2 < R2 e.1 then c e else 0 := by split_ifs <;> linarith
        have q3 : (0:ℝ) ≤ if e.1 ∈ S ∧ e.2 ∈ S ∧ 1/2 < x (i-1) e.1 then c e * (if x (i-1) e.1 - 1/2 ≤ a ∧ a < x (i-1) e.1 - 1/2 + l e then 1 else 0) else 0 := by
          split_ifs <;> simp [hce]
        have q4 : (0:ℝ) ≤ if e.1 ∈ S ∧ e.2 ∈ S ∧ x i e.2 < 1/2 then c e * (if 1/2 - x i e.2 ≤ b ∧ b < 1/2 - x i e.2 + l e then 1 else 0) else 0 := by
          split_ifs <;> simp [hce]
        by_cases hr : e.1 ∈ S ∧ e.2 ∈ S ∧ (if e.2 ∈ L then R1 e.2 else if e.2 ∈ T then R2 e.2 else i) < (if e.1 ∈ L then R1 e.1 else if e.1 ∈ T then R2 e.1 else i)
        swap
        · rw [if_neg hr]; linarith
        rw [if_pos hr]
        obtain ⟨z1, z2, z3⟩ := hr
        by_cases w2 : e.2 ∈ L
        · by_cases w1 : e.1 ∈ L
          · rw [if_pos w2, if_pos w1] at z3
            rw [if_pos (⟨w1, w2, z3⟩ : e.1 ∈ L ∧ e.2 ∈ L ∧ R1 e.2 < R1 e.1)]; linarith
          · have n1 : x (i-1) e.1 ≤ 1/2 + a := by by_contra hc'; exact w1 ((mL _).2 ⟨z1, not_le.1 hc'⟩)
            have n2 := ((mL _).1 w2).2
            have k3 : (if e.1 ∈ S ∧ e.2 ∈ S ∧ 1/2 < x (i-1) e.1 then c e * (if x (i-1) e.1 - 1/2 ≤ a ∧ a < x (i-1) e.1 - 1/2 + l e then 1 else 0) else 0) = c e := by
              rw [if_pos ⟨z1, z2, by linarith⟩, if_pos ⟨by linarith, by linarith⟩, mul_one]
            linarith
        · by_cases w1 : e.1 ∈ T
          · by_cases w3 : e.2 ∈ T
            · rw [if_neg w2, if_pos w3, if_neg (fun h' => dis _ h' w1), if_pos w1] at z3
              rw [if_pos (⟨w1, w3, z3⟩ : e.1 ∈ T ∧ e.2 ∈ T ∧ R2 e.2 < R2 e.1)]; linarith
            · have n1 : 1/2 - b ≤ x i e.2 := by by_contra hc'; exact w3 ((mT _).2 ⟨z2, not_le.1 hc'⟩)
              have n2 := ((mT _).1 w1).2
              have k4 : (if e.1 ∈ S ∧ e.2 ∈ S ∧ x i e.2 < 1/2 then c e * (if 1/2 - x i e.2 ≤ b ∧ b < 1/2 - x i e.2 + l e then 1 else 0) else 0) = c e := by
                rw [if_pos ⟨z1, z2, by linarith⟩, if_pos ⟨by linarith, by linarith⟩, mul_one]
              linarith
          · -- no reversal is possible
            exfalso
            rw [if_neg w2] at z3
            by_cases w4 : e.1 ∈ L
            · rw [if_pos w4] at z3
              have := (r1 _ w4).2.1
              split_ifs at z3 with w3
              · have := (s1 _ w3).1; omega
              · have := lohi _ z1; omega
            · rw [if_neg w4, if_neg w1] at z3
              split_ifs at z3 with w3
              · have := (s1 _ w3).1; omega
              · omega
      · -- the charge
        have hce := hc e he; have hle := hl e he
        have hq : 0 ≤ c e * l e := mul_nonneg hce hle
        have hh1 : (0:ℝ) ≤ h/d := by positivity
        have hh2 : (0:ℝ) < 1/d := by positivity
        have e0 : (2 + 2 * ((h+1:ℕ):ℝ) / d) = 2 + 2*(h/d) + 2*(1/d) := by push_cast; ring
        have e1 : (2 + 2 * (h:ℝ) / d) = 2 + 2*(h/d) := by ring
        rw [e0, e1]
        by_cases z : e.1 ∈ S ∧ e.2 ∈ S
        swap
        · have w1 : ¬ (e.1 ∈ L ∧ e.2 ∈ L) := fun h' => z ⟨((mL _).1 h'.1).1, ((mL _).1 h'.2).1⟩
          have w2 : ¬ (e.1 ∈ T ∧ e.2 ∈ T) := fun h' => z ⟨((mT _).1 h'.1).1, ((mT _).1 h'.2).1⟩
          have w3 : ¬ (e.1 ∈ S ∧ e.2 ∈ S ∧ 1/2 < x (i-1) e.1) := fun h' => z ⟨h'.1, h'.2.1⟩
          have w4 : ¬ (e.1 ∈ S ∧ e.2 ∈ S ∧ x i e.2 < 1/2) := fun h' => z ⟨h'.1, h'.2.1⟩
          rw [if_neg z, if_neg w1, if_neg w2, if_neg w3, if_neg w4]; norm_num
        rw [if_pos z]
        obtain ⟨z1, z2⟩ := z
        -- factor out `c * l`
        obtain ⟨A, hA, hA'⟩ : ∃ A : ℝ, (if e.1 ∈ S ∧ e.2 ∈ S ∧ 1/2 < x (i-1) e.1 then c e * l e * ((if x (i-1) e.1 - 1/2 ≤ a then 1 else 0) + 1/(d:ℝ)) else 0) = c e * l e * A ∧
            A ≤ 1/d + if e.1 ∈ L ∨ e.1 ∈ T then 0 else 1 := by
          by_cases g : 1/2 < x (i-1) e.1
          · refine ⟨_, if_pos ⟨z1, z2, g⟩, ?_⟩
            have gT : e.1 ∉ T := fun h' => by have := ((mT _).1 h').2; have := xm e.1; linarith
            by_cases g2 : x (i-1) e.1 - 1/2 ≤ a
            · have gL : e.1 ∉ L := fun h' => by have := ((mL _).1 h').2; linarith
              rw [if_pos g2, if_neg (by tauto)]; linarith
            · rw [if_neg g2]; split_ifs <;> linarith
          · refine ⟨0, by rw [if_neg (fun h' => g h'.2.2)]; ring, ?_⟩
            split_ifs <;> linarith
        obtain ⟨B, hB, hB'⟩ : ∃ B : ℝ, (if e.1 ∈ S ∧ e.2 ∈ S ∧ x i e.2 < 1/2 then c e * l e * ((if 1/2 - x i e.2 ≤ b then 1 else 0) + 1/(d:ℝ)) else 0) = c e * l e * B ∧
            B ≤ 1/d + if e.2 ∈ L ∨ e.2 ∈ T then 0 else 1 := by
          by_cases g : x i e.2 < 1/2
          · refine ⟨_, if_pos ⟨z1, z2, g⟩, ?_⟩
            have gL : e.2 ∉ L := fun h' => by have := ((mL _).1 h').2; have := xm e.2; linarith
            by_cases g2 : 1/2 - x i e.2 ≤ b
            · have gT : e.2 ∉ T := fun h' => by have := ((mT _).1 h').2; linarith
              rw [if_pos g2, if_neg (by tauto)]; linarith
            · rw [if_neg g2]; split_ifs <;> linarith
          · refine ⟨0, by rw [if_neg (fun h' => g h'.2.2)]; ring, ?_⟩
            split_ifs <;> linarith
        rw [hA, hB]
        obtain ⟨C, hC, hC'⟩ : ∃ C : ℝ, (if e.1 ∈ L ∧ e.2 ∈ L then c e * l e * (2 + 2*(h/d)) else 0) + (if e.1 ∈ T ∧ e.2 ∈ T then c e * l e * (2 + 2*((h:ℝ)/d)) else 0) = c e * l e * C ∧
            C + (if e.1 ∈ L ∨ e.1 ∈ T then (0:ℝ) else 1) + (if e.2 ∈ L ∨ e.2 ∈ T then (0:ℝ) else 1) ≤ 2 + 2*(h/d) := by
          by_cases g1 : e.1 ∈ L
          · have g2 := dis _ g1
            by_cases g3 : e.2 ∈ L
            · exact ⟨2 + 2*(h/d), by simp [g1, g2, g3], by simp [g1, g3]⟩
            · exact ⟨0, by simp [g1, g2, g3], by simp only [g1, true_or, if_true]; split_ifs <;> linarith⟩
          · by_cases g2 : e.1 ∈ T
            · by_cases g3 : e.2 ∈ T
              · exact ⟨2 + 2*(h/d), by simp [g1, g2, g3], by simp [g2, g3]⟩
              · exact ⟨0, by simp [g1, g2, g3], by simp only [g2, or_true, if_true]; split_ifs <;> linarith⟩
            · exact ⟨0, by simp [g1, g2], by simp only [g1, g2, or_self, if_false]; split_ifs <;> linarith⟩
        have : c e * l e * C + (c e * l e * A + c e * l e * B) ≤ c e * l e * (2 + 2*(h/d) + 2*(1/d)) := by
          rw [← mul_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hq
        rw [hC]; exact this
end CyclicFeedback
