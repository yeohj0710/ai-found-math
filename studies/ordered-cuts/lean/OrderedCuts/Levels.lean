import OrderedCuts.Median
import OrderedCuts.Defs

/-! The recursion of Lemma 4. -/

open Finset
set_option linter.all false
open scoped Classical
namespace OrderedCuts
lemma TT_pos (h : ℕ) : 0 < TT h := by cases h <;> simp [TT]
noncomputable def Xst (h : ℕ) : ℝ := 600 * 2^h - 98 * (h^2 + 4*h + 6)
/-- the constant at level `h` -/
noncomputable def Cst (h : ℕ) : ℝ := (h/(h+1)) * Xst h
lemma Xst_succ (h : ℕ) : Xst (h+1) = 2 * Xst h + 98 * ((h:ℝ)+1)^2 := by unfold Xst; push_cast; ring
lemma Xst_nonneg {h : ℕ} (hh : 1 ≤ h) : 0 ≤ Xst h := by
  induction h, hh using Nat.le_induction with
  | base => unfold Xst; norm_num
  | succ h _ ih => rw [Xst_succ]; positivity
lemma Cst_nonneg {h : ℕ} (hh : 1 ≤ h) : 0 ≤ Cst h := mul_nonneg (by positivity) (Xst_nonneg hh)
lemma Cst_le {h : ℕ} (hh : 1 ≤ h) : Cst h ≤ 600 * 2^h := by
  have h1 : (h:ℝ)/(h+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine (mul_le_of_le_one_left (Xst_nonneg hh) h1).trans ?_
  unfold Xst; have : (0:ℝ) ≤ 98 * (h^2 + 4*h + 6) := by positivity
  linarith
/-- the discarded fraction at level `h+1` -/
noncomputable def aa (h : ℕ) : ℝ := 1/(16*((h:ℝ)+1)^2)
lemma aa_pos (h : ℕ) : 0 < aa h := by unfold aa; positivity
lemma aa_lt (h : ℕ) : aa h < 1/4 := by
  unfold aa; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have : (0:ℝ) ≤ h := Nat.cast_nonneg h
  nlinarith
lemma Cst_step {h : ℕ} (hh : 1 ≤ h) : Cst h / (1/2 - 2*aa h) + (3 / aa h + 1) ≤ Cst (h+1) := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have X0 := Xst_nonneg hh
  have e2 : 3 / aa h = 48 * ((h:ℝ)+1)^2 := by unfold aa; field_simp; norm_num
  have e3 : (1/2 - 2*aa h) = (4*((h:ℝ)+1)^2 - 1) / (8*((h:ℝ)+1)^2) := by unfold aa; field_simp; ring
  have p : 0 < 4*((h:ℝ)+1)^2 - 1 := by nlinarith
  have r : (h:ℝ)/(h+1) / (1/2 - 2*aa h) ≤ 2 * ((h+1)/(h+2)) := by
    rw [e3, div_div_eq_mul_div, div_mul_eq_mul_div, div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * ((h:ℝ)+1) * ((h+1) * (4*(h+1)^2 - 1)) - h * (8*(h+1)^2) * (h+2) = 6 * (h+1)^2 := by ring
    nlinarith
  have g : (1/2:ℝ) ≤ (h+1)/(h+2) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have e4 : Cst (h+1) = ((h+1)/(h+2)) * (2 * Xst h + 98 * ((h:ℝ)+1)^2) := by
    unfold Cst; rw [Xst_succ]; push_cast; ring_nf
  have e5 : Cst h / (1/2 - 2*aa h) = (h:ℝ)/(h+1) / (1/2 - 2*aa h) * Xst h := by unfold Cst; ring
  rw [e5, e4, e2]
  have m1 := mul_le_mul_of_nonneg_right r X0
  have m2 : (1/2:ℝ) * (98 * ((h:ℝ)+1)^2) ≤ (h+1)/(h+2) * (98 * ((h:ℝ)+1)^2) := mul_le_mul_of_nonneg_right g (by positivity)
  nlinarith
/-- **Lemma 4 with the random numbers fixed.** -/
theorem levels {ι V : Type*} (E : Finset ι) (s t : ι → V) (c : ι → ℝ) (hc : ∀ e ∈ E, 0 ≤ c e) :
    ∀ h, 1 ≤ h → ∀ (X : V → ℕ → ℝ) (ε : ι → ℝ), (∀ v, Prof (TT h) (X v)) → (∀ e ∈ E, ∀ j, |X (s e) j - X (t e) j| ≤ ε e) →
      ∃ R : V → ℕ, (∀ v, Ok (X v) (R v)) ∧ ∑ e ∈ E, c e * (if R (s e) = R (t e) then 0 else 1) ≤ Cst h * ∑ e ∈ E, c e * ε e := by
  intro h hh
  induction h, hh using Nat.le_induction with
  | base =>
    intro X ε hX hε
    obtain ⟨U, u1, u2, u3⟩ := avg E c (fun e => X (s e) 1) (fun e => X (t e) 1) hc one_pos
    refine ⟨fun v => if U ≤ X v 1 then 1 else 2, fun v => ?_, ?_⟩
    · simp only; split_ifs with h1
      · exact ⟨by linarith, by rw [show 1-1 = 0 from rfl, (hX v).zero]; norm_num⟩
      · exact ⟨by rw [show X v 2 = 1 from (hX v).one]; norm_num, by rw [show 2-1 = 1 from rfl]; linarith [not_le.1 h1]⟩
    · have h0 : 0 ≤ ∑ e ∈ E, c e * ε e := sum_nonneg fun e he => mul_nonneg (hc e he) ((abs_nonneg _).trans (hε e he 0))
      have h1 : (1:ℝ) ≤ Cst 1 := by unfold Cst Xst; norm_num
      calc _ ≤ ∑ e ∈ E, c e * (if (U ≤ X (s e) 1 ↔ U ≤ X (t e) 1) then 0 else 1) := by
            refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (hc e he)
            by_cases a : U ≤ X (s e) 1 <;> by_cases b : U ≤ X (t e) 1 <;> simp [a, b]
        _ ≤ _ := u3
        _ ≤ 1 * ∑ e ∈ E, c e * ε e := by
            rw [div_one, one_mul]; exact sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hε e he 1) (hc e he)
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 h0
  | succ h hh ih =>
    intro X ε hX hε
    have a0 := aa_pos h
    have a1 := aa_lt h
    have hD := TT_pos h
    have hM : TT (h+1) ≤ 2^(TT h) := le_rfl
    obtain ⟨a, ha⟩ : ∃ a, a = aa h := ⟨_, rfl⟩
    obtain ⟨M, hMd⟩ : ∃ M, M = TT (h+1) := ⟨_, rfl⟩
    obtain ⟨D, hDd⟩ : ∃ D, D = TT h := ⟨_, rfl⟩
    rw [← ha] at a0 a1; rw [← hMd, ← hDd] at hM; rw [← hDd] at hD; rw [← hMd] at hX
    have hq : 0 < 1/2 - 2*a := by linarith
    obtain ⟨J, j1, j2⟩ := ih (fun v => zz a D M (X v)) (fun e => ε e / (1/2 - 2*a)) (fun v => by rw [← hDd]; exact zz_prof a0 a1 hD (hX v))
      (fun e he j => zz_close a0 a1 (hX _) (hX _) (hε e he) j)
    have ε0 : ∀ e ∈ E, 0 ≤ ε e := fun e he => (abs_nonneg _).trans (hε e he 0)
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ e ∈ E, c e * ε e := ⟨_, rfl⟩
    have S0 : 0 ≤ S := by rw [hS]; exact sum_nonneg fun e he => mul_nonneg (hc e he) (ε0 e he)
    obtain ⟨U, u1, u2, u3⟩ := avg E c (fun e => X (s e) (sp (X (s e)) M (J (s e) - 1))) (fun e => X (t e) (sp (X (s e)) M (J (s e) - 1))) hc one_pos
    obtain ⟨θ, t1, t2, t3⟩ := avg (E.disjSum E) (Sum.elim c c) (Sum.elim (fun e => X (s e) (SI (X (s e)) M (J (s e) - 1)).1) fun e => 1 - X (s e) (SI (X (s e)) M (J (s e) - 1)).2)
      (Sum.elim (fun e => X (t e) (SI (X (s e)) M (J (s e) - 1)).1) fun e => 1 - X (t e) (SI (X (s e)) M (J (s e) - 1)).2)
      (by rintro (e | e) he <;> simp at he <;> exact hc e he) a0
    rw [sum_disjSum, sum_disjSum] at t3
    simp only [Sum.elim_inl, Sum.elim_inr] at t3
    have b1 : ∑ e ∈ E, c e * |X (s e) (sp (X (s e)) M (J (s e) - 1)) - X (t e) (sp (X (s e)) M (J (s e) - 1))| ≤ S := by
      rw [hS]; exact sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hε e he _) (hc e he)
    have b2 : ∑ e ∈ E, c e * |X (s e) (SI (X (s e)) M (J (s e) - 1)).1 - X (t e) (SI (X (s e)) M (J (s e) - 1)).1| ≤ S := by
      rw [hS]; exact sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hε e he _) (hc e he)
    have b3 : ∑ e ∈ E, c e * |1 - X (s e) (SI (X (s e)) M (J (s e) - 1)).2 - (1 - X (t e) (SI (X (s e)) M (J (s e) - 1)).2)| ≤ S := by
      rw [hS]; refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (hc e he)
      rw [show ∀ p q : ℝ, 1 - p - (1 - q) = -(p - q) by intros; ring, abs_neg]; exact hε e he _
    refine ⟨fun v => ret D M θ U (X v) (J v), fun v => ret_ok a0 a1 t1 t2 u1 u2 hD hM (hX v) (j1 v), ?_⟩
    -- one edge
    have edge : ∀ e ∈ E, c e * (if ret D M θ U (X (s e)) (J (s e)) = ret D M θ U (X (t e)) (J (t e)) then 0 else 1) ≤
        c e * (if J (s e) = J (t e) then 0 else 1) + c e * (if (U ≤ X (s e) (sp (X (s e)) M (J (s e) - 1)) ↔ U ≤ X (t e) (sp (X (s e)) M (J (s e) - 1))) then 0 else 1)
        + (c e * (if (θ ≤ X (s e) (SI (X (s e)) M (J (s e) - 1)).1 ↔ θ ≤ X (t e) (SI (X (s e)) M (J (s e) - 1)).1) then 0 else 1)
          + c e * (if (θ ≤ 1 - X (s e) (SI (X (s e)) M (J (s e) - 1)).2 ↔ θ ≤ 1 - X (t e) (SI (X (s e)) M (J (s e) - 1)).2) then 0 else 1)) + c e * (ε e / a) := by
      intro e he
      have c0 := hc e he
      have n1 : ∀ (P : Prop) [Decidable P], 0 ≤ c e * (if P then (0:ℝ) else 1) := fun P _ => mul_nonneg c0 (by split_ifs <;> norm_num)
      have n2 : 0 ≤ c e * (ε e / a) := mul_nonneg c0 (div_nonneg (ε0 e he) a0.le)
      by_cases q0 : ret D M θ U (X (s e)) (J (s e)) = ret D M θ U (X (t e)) (J (t e))
      · rw [if_pos q0, mul_zero]
        exact add_nonneg (add_nonneg (add_nonneg (n1 _) (n1 _)) (add_nonneg (n1 _) (n1 _))) n2
      rw [if_neg q0, mul_one]
      by_cases q1 : J (s e) = J (t e)
      swap
      · rw [if_neg q1, mul_one]
        have := add_nonneg (n1 (θ ≤ X (s e) (SI (X (s e)) M (J (s e) - 1)).1 ↔ θ ≤ X (t e) (SI (X (s e)) M (J (s e) - 1)).1)) (n1 (θ ≤ 1 - X (s e) (SI (X (s e)) M (J (s e) - 1)).2 ↔ θ ≤ 1 - X (t e) (SI (X (s e)) M (J (s e) - 1)).2))
        linarith [n1 (U ≤ X (s e) (sp (X (s e)) M (J (s e) - 1)) ↔ U ≤ X (t e) (sp (X (s e)) M (J (s e) - 1)))]
      by_cases q2 : a ≤ ε e
      · have : c e * 1 ≤ c e * (ε e / a) := mul_le_mul_of_nonneg_left ((one_le_div a0).2 q2) c0
        have := add_nonneg (n1 (θ ≤ X (s e) (SI (X (s e)) M (J (s e) - 1)).1 ↔ θ ≤ X (t e) (SI (X (s e)) M (J (s e) - 1)).1)) (n1 (θ ≤ 1 - X (s e) (SI (X (s e)) M (J (s e) - 1)).2 ↔ θ ≤ 1 - X (t e) (SI (X (s e)) M (J (s e) - 1)).2))
        linarith [n1 (U ≤ X (s e) (sp (X (s e)) M (J (s e) - 1)) ↔ U ≤ X (t e) (sp (X (s e)) M (J (s e) - 1))), n1 (J (s e) = J (t e))]
      have same : SI (X (s e)) M (J (s e) - 1) = SI (X (t e)) M (J (s e) - 1) := by
        by_contra hne
        have g := (diverge (hX _) (hX _) (hε e he) _ hne).1
        have := (ok_depth a0 a1 hD (hX _) (j1 (s e))).2.2.1
        linarith [not_le.1 q2]
      have same2 : sp (X (t e)) M (J (s e) - 1) = sp (X (s e)) M (J (s e) - 1) := by unfold sp; rw [same]
      have m1 := n1 (J (s e) = J (t e))
      by_cases r1 : (U ≤ X (s e) (sp (X (s e)) M (J (s e) - 1)) ↔ U ≤ X (t e) (sp (X (s e)) M (J (s e) - 1)))
      swap
      · rw [if_neg r1]
        have := add_nonneg (n1 (θ ≤ X (s e) (SI (X (s e)) M (J (s e) - 1)).1 ↔ θ ≤ X (t e) (SI (X (s e)) M (J (s e) - 1)).1)) (n1 (θ ≤ 1 - X (s e) (SI (X (s e)) M (J (s e) - 1)).2 ↔ θ ≤ 1 - X (t e) (SI (X (s e)) M (J (s e) - 1)).2))
        linarith
      by_cases r2 : (θ ≤ X (s e) (SI (X (s e)) M (J (s e) - 1)).1 ↔ θ ≤ X (t e) (SI (X (s e)) M (J (s e) - 1)).1)
      swap
      · rw [if_neg r2]
        linarith [n1 (θ ≤ 1 - X (s e) (SI (X (s e)) M (J (s e) - 1)).2 ↔ θ ≤ 1 - X (t e) (SI (X (s e)) M (J (s e) - 1)).2), n1 (U ≤ X (s e) (sp (X (s e)) M (J (s e) - 1)) ↔ U ≤ X (t e) (sp (X (s e)) M (J (s e) - 1)))]
      by_cases r3 : (θ ≤ 1 - X (s e) (SI (X (s e)) M (J (s e) - 1)).2 ↔ θ ≤ 1 - X (t e) (SI (X (s e)) M (J (s e) - 1)).2)
      swap
      · rw [if_neg r3]
        linarith [n1 (θ ≤ X (s e) (SI (X (s e)) M (J (s e) - 1)).1 ↔ θ ≤ X (t e) (SI (X (s e)) M (J (s e) - 1)).1), n1 (U ≤ X (s e) (sp (X (s e)) M (J (s e) - 1)) ↔ U ≤ X (t e) (sp (X (s e)) M (J (s e) - 1)))]
      exfalso; apply q0
      rw [← q1]; unfold ret
      rw [← same, same2]
      simp only [r1, r2, r3]
    refine (sum_le_sum edge).trans ?_
    simp only [sum_add_distrib]
    have j2' : ∑ e ∈ E, c e * (ε e / (1/2 - 2*a)) = S / (1/2 - 2*a) := by rw [hS, sum_div]; exact sum_congr rfl fun e _ => by ring
    have j3' : ∑ e ∈ E, c e * (ε e / a) = S / a := by rw [hS, sum_div]; exact sum_congr rfl fun e _ => by ring
    rw [j2'] at j2; rw [j3', ← hS]
    rw [div_one] at u3
    have t4 := t3.trans (div_le_div_of_nonneg_right (add_le_add b2 b3) a0.le)
    have fin := mul_le_mul_of_nonneg_right (Cst_step hh) S0
    rw [← ha] at fin
    have e6 : (Cst h / (1/2 - 2*a) + (3 / a + 1)) * S = Cst h * (S / (1/2 - 2*a)) + S + (S + S)/a + S/a := by ring
    rw [e6] at fin
    refine le_trans ?_ fin
    exact add_le_add (add_le_add (add_le_add j2 (u3.trans b1)) t4) le_rfl
end OrderedCuts
