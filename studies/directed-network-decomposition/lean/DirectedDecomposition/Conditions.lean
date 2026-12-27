import DirectedDecomposition.StateStep

/-! Abstract form of the numerical conditions (section 7). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

theorem numP_ok {k : ℕ} {kr Xc a Λ n x x' y y' ρ W : ℝ} {nn mb Mb : ℕ → ℝ} (hk : 1 ≤ kr) (hX : 1 ≤ Xc) (ha : 0 ≤ a) (hΛ : 0 < Λ) (hn : 0 < n)
    (hρ : 0 < ρ) (hnn : ∀ j, 0 < nn j) (hmb : ∀ j, 0 < mb j) (hMb : ∀ j, 0 < Mb j)
    (m1 : ∀ j, Λ * mb j ≤ mb (j+1))
    (m2 : ∀ i j, j ≤ i → i + 1 < k → Λ^2 * (nn i * Mb j) ≤ W * (mb (i+1) * mb (j+1)))
    (m3 : ∀ i j, (Λ * nn i) * nn j * ρ ≤ mb (i+1) * mb j)
    (F1 : a * (64 * kr * Xc) ≤ Λ) (F2 : W * Xc^2 ≤ Λ * n)
    (hx0 : 0 ≤ x) (hx : x ≤ 2) (hx' : x' ≤ 2) (hx0' : 0 ≤ x') (hy0 : 0 ≤ y) (hy : y ≤ 1) (hy' : y + 1 / (4 * kr) ≤ y') :
    NumP k Xc a (fun j => x * nn j) (fun j => x' * nn j) (fun j => Xc * Mb j / n) (fun j => Λ * nn j * ρ / (64 * kr * Xc))
      (fun i j => y / Xc * (mb i * mb j)) (fun i j => y' / Xc * (mb i * mb j)) (fun i j => mb i * mb j / (16 * kr * Xc)) := by
  have hX0 : 0 < Xc := by linarith
  have hk0 : 0 < kr := by linarith
  have F1' : a ≤ Λ / (64 * kr * Xc) := by rw [le_div_iff₀ (by positivity)]; exact F1
  have hyX : y / Xc ≤ 1 / Xc := div_le_div_of_nonneg_right hy hX0.le
  have hy0X : 0 ≤ y / Xc := div_nonneg hy0 hX0.le
  have hlin : ∀ i j, a * (y / Xc * (mb i * mb j)) ≤ mb i * (Λ * mb j) / (16 * kr * Xc) / Xc := by
    intro i j
    have h1 := hmb i; have h2 := hmb j
    calc _ ≤ Λ / (64 * kr * Xc) * (1 / Xc * (mb i * mb j)) := by gcongr
      _ = (1/4) * (mb i * (Λ * mb j) / (16 * kr * Xc) / Xc) := by field_simp; norm_num
      _ ≤ _ := by have : 0 ≤ mb i * (Λ * mb j) / (16 * kr * Xc) / Xc := by positivity
                  linarith
  have key : ∀ i j, j ≤ i → i + 1 < k → a * (Xc * Mb j / n * (x * nn i)) ≤ mb (i+1) * mb (j+1) / (32 * kr * Xc) / Xc := by
    intro i j hij hik
    have h1 := hnn i; have h2 := hMb j; have h3 := hmb (i+1); have h4 := hmb (j+1)
    have h5 := m2 i j hij hik
    have h6 : nn i * Mb j ≤ W * (mb (i+1) * mb (j+1)) / Λ^2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have hW0 : 0 ≤ W * (mb (i+1) * mb (j+1)) := le_trans (by positivity) h5
    have h7 : W * (mb (i+1) * mb (j+1)) * Xc^2 ≤ Λ * n * (mb (i+1) * mb (j+1)) := by
      have := mul_le_mul_of_nonneg_right F2 (show 0 ≤ mb (i+1) * mb (j+1) by positivity); linarith
    calc a * (Xc * Mb j / n * (x * nn i)) = a * x * (Xc / n) * (nn i * Mb j) := by ring
      _ ≤ (Λ / (64 * kr * Xc)) * 2 * (Xc / n) * (W * (mb (i+1) * mb (j+1)) / Λ^2) := by gcongr
      _ = (W * (mb (i+1) * mb (j+1)) * Xc^2) / (32 * kr * n * Λ * Xc^2) := by field_simp; ring
      _ ≤ (Λ * n * (mb (i+1) * mb (j+1))) / (32 * kr * n * Λ * Xc^2) := by gcongr
      _ = _ := by field_simp
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j hi hj => ?_, fun i j => ?_⟩
  · have h1 := hmb i; have h2 := hmb j; positivity
  · refine (hlin i j).trans ?_
    have h1 := hmb i
    have := m1 j
    gcongr
  · have h2 : a * (y / Xc * (mb i * mb j)) = a * (y / Xc * (mb j * mb i)) := by ring
    show a * (y / Xc * (mb i * mb j)) ≤ mb (i+1) * mb j / (16 * kr * Xc) / Xc
    rw [h2]
    refine (hlin j i).trans ?_
    have h1 := hmb j
    have := m1 i
    rw [mul_comm (mb (i+1))]
    gcongr
  · have h1 := hmb i; have h2 := hmb j
    have hs : a^2 * (2 * (y / Xc * (mb i * mb j))) ≤ mb (i+1) * mb (j+1) / (32 * kr * Xc) / Xc := by
      calc _ ≤ (Λ / (64 * kr * Xc))^2 * (2 * (1 / Xc * (mb i * mb j))) := by gcongr
        _ = ((Λ * mb i) * (Λ * mb j) / (32 * kr * Xc) / Xc) * (1 / (64 * kr * Xc)) := by field_simp; norm_num
        _ ≤ ((Λ * mb i) * (Λ * mb j) / (32 * kr * Xc) / Xc) * 1 := by
            gcongr
            rw [div_le_one (by positivity)]; nlinarith
        _ ≤ _ := by rw [mul_one]; have := m1 i; have := m1 j; have := hmb (i+1); gcongr
    have hf : a * (if j ≤ i then Xc * Mb j / n * (x * nn i) else Xc * Mb i / n * (x * nn j)) ≤ mb (i+1) * mb (j+1) / (32 * kr * Xc) / Xc := by
      split_ifs with hij
      · exact key i j hij hi
      · rw [mul_comm (mb (i+1))]; exact key j i (not_le.mp hij).le hj
    have e : mb (i+1) * mb (j+1) / (16 * kr * Xc) / Xc = mb (i+1) * mb (j+1) / (32 * kr * Xc) / Xc + mb (i+1) * mb (j+1) / (32 * kr * Xc) / Xc := by
      field_simp; ring
    show a * (if j ≤ i then Xc * Mb j / n * (x * nn i) else Xc * Mb i / n * (x * nn j)) + a^2 * (2 * (y / Xc * (mb i * mb j))) ≤ mb (i+1) * mb (j+1) / (16 * kr * Xc) / Xc
    rw [e]; exact add_le_add hf hs
  · have hE : ∀ i j, ee (fun j => Λ * nn j * ρ / (64 * kr * Xc)) i * (x' * nn j) ≤ mb i * mb j / (32 * kr * Xc) := by
      intro i j
      have h1 := hmb i; have h2 := hmb j
      cases i with
      | zero => simp only [ee, zero_mul]; positivity
      | succ i =>
        have h3 := hnn i; have h4 := hnn j
        show Λ * nn i * ρ / (64 * kr * Xc) * (x' * nn j) ≤ _
        calc _ ≤ Λ * nn i * ρ / (64 * kr * Xc) * (2 * nn j) := by gcongr
          _ = ((Λ * nn i) * nn j * ρ) / (32 * kr * Xc) := by field_simp; norm_num
          _ ≤ _ := by have := m3 i j; gcongr
    have h1 := hmb i; have h2 := hmb j
    have e1 := hE i j
    have e2 := hE j i
    rw [mul_comm (mb j)] at e2
    have h3 : (y + 1 / (4 * kr)) / Xc * (mb i * mb j) ≤ y' / Xc * (mb i * mb j) := by gcongr
    have e : (y + 1 / (4 * kr)) / Xc * (mb i * mb j) = y / Xc * (mb i * mb j) + 3 * (mb i * mb j / (16 * kr * Xc)) + (mb i * mb j / (32 * kr * Xc) + mb i * mb j / (32 * kr * Xc)) := by
      field_simp; ring
    show y / Xc * (mb i * mb j) + 3 * (mb i * mb j / (16 * kr * Xc)) + ee (fun j => Λ * nn j * ρ / (64 * kr * Xc)) i * (x' * nn j) + x' * nn i * ee (fun j => Λ * nn j * ρ / (64 * kr * Xc)) j ≤ y' / Xc * (mb i * mb j)
    linarith

theorem numK_ok {k g n b b' rs h : ℕ} {kr Xc a Λ lam τ x x' y ρ E1 E2 : ℝ} {nn Mb : ℕ → ℝ} (hk2 : 2 ≤ k) (hk : 1 ≤ kr) (hX : 1 ≤ Xc)
    (hadef : a = (8 * h + 10) * lam) (hΛ : 0 < Λ) (hnpos : 0 < n)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hnn : ∀ j, 0 < nn j) (hMb : ∀ j, 0 < Mb j) (hnnS : ∀ j, nn (j+1) = Λ * nn j)
    (hE1 : 0 < E1) (hE12 : E1 ≤ E2)
    (F1 : a * (64 * kr * Xc) ≤ Λ)
    (F3 : nn (k-1) / E1 ≤ n) (F3' : Mb (k-1) ≤ n)
    (F4 : (4 * h + 1) * 2 * nn (k-1) * 2^h * Xc * (64 * kr * Xc) ≤ Λ * ρ * E2 * (n:ℝ)^2)
    (F5 : 2 * Xc * E1 ≤ 2^h) (F6 : 2 * Xc * E2 * τ ≤ 1) (F7 : (2:ℝ)^h * τ ≤ 1)
    (hb : b' + 12 * n ≤ b) (hb2 : 2 * n < b - 8 * n) (hrs : b ≤ rs) (hrad : 4 * rs + 24 * n + 1 < g)
    (hlam : 0 ≤ lam) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hpow : 1 + τ < τ * (1 + lam)^n)
    (hx0 : 0 ≤ x) (hx : x ≤ 2) (hx' : x + 1 / kr ≤ x') (hy0 : 0 ≤ y) (hy : y ≤ 1) :
    NumK k g n b b' rs h Xc lam τ (2 * nn (k-1) / n) (fun j => x * nn j) (fun j => x' * nn j) Mb (fun j => nn j / E1) (fun j => nn j / E2)
      (fun j => Xc * Mb j / n) (fun j => Xc * (nn j / E2) / n) (fun j => Λ * nn j / (2 * kr)) (fun j => Λ * nn j * ρ / (64 * kr * Xc))
      (fun i j => y / Xc * (Mb i * Mb j)) := by
  have hX0 : 0 < Xc := by linarith
  have hk0 : 0 < kr := by linarith
  have hn : (0:ℝ) < n := by exact_mod_cast hnpos
  have hE2 : 0 < E2 := by linarith
  have hxx : x ≤ x' := by have : 0 ≤ 1 / kr := by positivity
                          linarith
  have F1' : a ≤ Λ / (64 * kr * Xc) := by rw [le_div_iff₀ (by positivity)]; exact F1
  refine ⟨hk2, hX0, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, hMb, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, hnpos, F3, F3', hb, hb2, hrs, ?_, ?_,
    hlam, hτ, hτ1, hpow, hrad, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, F7, fun i j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have := hMb j; positivity
  · have := hnn j; positivity
  · have := hnn j; positivity
  · have := hnn j; positivity
  · have := hnn j; positivity
  · have := hnn j; positivity
  · have := hnn j; positivity
  · have := hnn j; exact div_le_div_of_nonneg_left this.le hE1 hE12
  · have := hnn (k-1); positivity
  · have h1 := hnn (k-1)
    show x * nn (k-1) ≤ n * (2 * nn (k-1) / n)
    have : (n:ℝ) * (2 * nn (k-1) / n) = 2 * nn (k-1) := by field_simp
    rw [this]; gcongr
  · apply le_of_eq; show Xc * Mb j = n * (Xc * Mb j / n); field_simp
  · apply le_of_eq; show Xc * (nn j / E2) = n * (Xc * (nn j / E2) / n); field_simp
  · have h1 := hnn j
    show Xc * (x * nn j) ≤ 2^h * (nn j / E1)
    calc _ ≤ Xc * (2 * nn j) := by gcongr
      _ = (2 * Xc * E1) * (nn j / E1) := by field_simp
      _ ≤ _ := by gcongr
  · have h1 := hnn j
    show Xc * (x * nn j) * τ ≤ nn j / E2
    calc _ ≤ Xc * (2 * nn j) * τ := by gcongr
      _ = (2 * Xc * E2 * τ) * (nn j / E2) := by field_simp
      _ ≤ 1 * (nn j / E2) := by gcongr
      _ = _ := one_mul _
  · have h1 := hMb i; have h2 := hMb j
    show Xc * (y / Xc * (Mb i * Mb j)) ≤ Mb i * Mb j
    calc _ = y * (Mb i * Mb j) := by field_simp
      _ ≤ 1 * (Mb i * Mb j) := by gcongr
      _ = _ := one_mul _
  · have h1 := hnn j
    show (4 * (h:ℝ) + 1) * (2 * nn (k-1) / n) * 2^h * (Xc * (nn j / E2) / n) ≤ Λ * nn j * ρ / (64 * kr * Xc)
    have e : (4 * (h:ℝ) + 1) * (2 * nn (k-1) / n) * 2^h * (Xc * (nn j / E2) / n) =
        ((4 * h + 1) * 2 * nn (k-1) * 2^h * Xc * (64 * kr * Xc)) * (nn j / (E2 * n^2 * (64 * kr * Xc))) := by field_simp
    rw [e]
    calc _ ≤ (Λ * ρ * E2 * (n:ℝ)^2) * (nn j / (E2 * n^2 * (64 * kr * Xc))) := by gcongr
      _ = _ := by field_simp
  · have h1 := hnn j
    show ((8 * (h:ℝ) + 10) * lam) * (x * nn j) ≤ Λ * nn j / (2 * kr) / Xc
    rw [← hadef]
    have ha0 : 0 ≤ a := by rw [hadef]; positivity
    calc _ ≤ Λ / (64 * kr * Xc) * (2 * nn j) := by gcongr
      _ = (1/16) * (Λ * nn j / (2 * kr) / Xc) := by field_simp; norm_num
      _ ≤ _ := by have : 0 ≤ Λ * nn j / (2 * kr) / Xc := by positivity
                  linarith
  · have h1 := hnn j; show x * nn j ≤ x' * nn j; gcongr
  · have h1 := hnn j
    show x * nn (j+1) + Λ * nn j / (2 * kr) + Λ * nn j * ρ / (64 * kr * Xc) ≤ x' * nn (j+1)
    rw [hnnS]
    have h2 : Λ * nn j * ρ / (64 * kr * Xc) ≤ Λ * nn j / (2 * kr) := by
      apply div_le_div₀ (by positivity) _ (by positivity) _
      · exact mul_le_of_le_one_right (by positivity) hρ1
      · nlinarith
    have h3 : (x + 1 / kr) * (Λ * nn j) ≤ x' * (Λ * nn j) := by gcongr
    have h4 : (x + 1 / kr) * (Λ * nn j) = x * (Λ * nn j) + Λ * nn j / (2 * kr) + Λ * nn j / (2 * kr) := by field_simp; ring
    linarith

end Decomp
