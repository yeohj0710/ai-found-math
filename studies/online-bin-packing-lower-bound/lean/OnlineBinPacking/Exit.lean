import OnlineBinPacking.Adaptive
import OnlineBinPacking.OneBin

/-! One exit: adaptive items, three choices, offline packings (sections 4 to 7). -/

open Finset
set_option linter.all false
namespace OnlineBinPacking
variable {A : Alg}
lemma load_nonneg {b : ℕ} {P S : List ℝ} (h : Sizes S) : 0 ≤ load b (place A P S) := by
  have := load_place (A := A) (b := b) (P := P) (s := 0) fun x hx => (h x hx).1.le
  simpa using this
lemma Sizes.append {l l' : List ℝ} (h : Sizes l) (h' : Sizes l') : Sizes (l ++ l') := by
  intro x hx; rcases List.mem_append.1 hx with h1 | h1
  · exact h x h1
  · exact h' x h1
lemma sizes_rep {n : ℕ} {x : ℝ} (h : 0 < x) (h' : x ≤ 1) : Sizes (List.replicate n x) := by
  intro y hy; rw [List.eq_of_mem_replicate hy]; exact ⟨h, h'⟩
lemma coe_rep (n : ℕ) (x : ℝ) : ((List.replicate n x : List ℝ) : Multiset ℝ) = n • ({x} : Multiset ℝ) := by
  rw [Multiset.coe_replicate, Multiset.nsmul_singleton]
lemma load_rep {b n : ℕ} {x : ℝ} {P : List ℝ} : x * cnt b (place A P (List.replicate n x)) ≤ load b (place A P (List.replicate n x)) :=
  load_place fun y hy => (List.eq_of_mem_replicate hy).ge

/-- indicator that bin `b` is in use after `l` -/
noncomputable def ind (A : Alg) (l : List ℝ) (b : ℕ) : ℝ := if 0 < cnt b (run A l) then 1 else 0

/-- the bins of one exit, one by one -/
lemma pointwise {γ w Lt La : ℝ} {X x a n p q r s : ℕ} (h : Bin γ Lt La X a n p q r s) (hx : X = 0 ↔ x = 0) (hL0 : 0 ≤ Lt) (hLa : 0 ≤ La)
    (hL : x = 0 → 0 < a → ((1+ta)*a + 5*γ)/7 ≤ La) (hw : 0 ≤ w) :
    (if X = 0 then ((a+n+p+q+r+s : ℕ) : ℝ) else 0) + (w-1) * (if x = 0 ∧ 0 < a then 1 else 0) + (w+5) * (if 0 < x then 1 else 0) ≤
      w * (if 0 < x + a then 1 else 0) + (if 0 < x + a + n then 1 else 0) + (if 0 < x + a + p then 1 else 0) + (if 0 < x + a + (p + q) then 1 else 0)
        + (if 0 < x + a + r then 1 else 0) + (if 0 < x + a + (r + s) then 1 else 0) := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · have hX : X = 0 := hx.2 h0
    subst h0; subst hX
    rcases Nat.eq_zero_or_pos a with h1 | h1
    · subst h1
      obtain ⟨b1, b2, b3, b4, b5⟩ := h.later hL0 hLa
      have : ((0+n+p+q+r+s : ℕ) : ℝ) ≤ (if 0 < n then 1 else 0) + (if 0 < p then 1 else 0) + (if 0 < p + q then 1 else 0) + (if 0 < r then 1 else 0) + (if 0 < r + s then 1 else 0) := by
        have : (0+n+p+q+r+s : ℕ) ≤ (if 0 < n then 1 else 0) + (if 0 < p then 1 else 0) + (if 0 < p + q then 1 else 0) + (if 0 < r then 1 else 0) + (if 0 < r + s then 1 else 0) := by
          split_ifs <;> omega
        have h2 : ((0+n+p+q+r+s : ℕ) : ℝ) ≤ (((if 0 < n then 1 else 0) + (if 0 < p then 1 else 0) + (if 0 < p + q then 1 else 0) + (if 0 < r then 1 else 0) + (if 0 < r + s then 1 else 0) : ℕ) : ℝ) := by
          exact_mod_cast this
        refine h2.trans (le_of_eq ?_); push_cast; rfl
      simp only [zero_add, lt_irrefl, and_false, if_true, if_false, mul_zero, add_zero] at this ⊢
      linarith
    · have h5 := h.five h1 hL0 (hL rfl h1)
      have h6 : ((a+n+p+q+r+s : ℕ) : ℝ) ≤ 6 := by exact_mod_cast h5
      have e1 : 0 < 0 + a := by omega
      have e2 : 0 < 0 + a + n := by omega
      have e3 : 0 < 0 + a + p := by omega
      have e4 : 0 < 0 + a + (p+q) := by omega
      have e5 : 0 < 0 + a + r := by omega
      have e6 : 0 < 0 + a + (r+s) := by omega
      simp only [e1, e2, e3, e4, e5, e6, h1, and_self, if_true, lt_irrefl, if_false]
      linarith
  · have hX : X ≠ 0 := fun e => by have := hx.1 e; omega
    have h0' : x ≠ 0 := by omega
    have e1 : 0 < x + a := by omega
    have e2 : 0 < x + a + n := by omega
    have e3 : 0 < x + a + p := by omega
    have e4 : 0 < x + a + (p+q) := by omega
    have e5 : 0 < x + a + r := by omega
    have e6 : 0 < x + a + (r+s) := by omega
    simp only [e1, e2, e3, e4, e5, e6, h0, hX, h0', false_and, if_true, if_false]
    linarith

theorem exit (hA : Valid A) {t w K : ℝ} (hw : 0 ≤ w) {T : List ℝ} (hT : Sizes T) {G : Multiset ℝ} {j : ℕ}
    (hG : (T : Multiset ℝ) = (12*j) • G) (hGs : G.sum ≤ 1/42 - 9*ta) {X : ℕ → ℕ} {Z : ℕ → Prop}
    (h1 : ∀ b, (X b:ℝ)/12642 - 126420*ta ≤ load b (run A T)) (h2 : ∀ b, Z b → (X b:ℝ)*(1+28*ta)/12642 ≤ load b (run A T))
    (h3 : ∀ b, X b = 0 ↔ cnt b (run A T) = 0) (hK : ∀ l m, Sizes l → Fits (l : Multiset ℝ) m → (cost A l : ℝ) ≤ t*m + K) :
    ∃ (g : ℕ → ℕ) (o p : ℕ) (B0 : Finset ℕ), o ≤ 12*p ∧ 12*p ≤ o + 11 ∧
      (∀ b, X b + 1806 * g b ≤ 12642) ∧ (∀ b, Z b → 0 < X b → X b + 1806 * g b < 12642) ∧
      ∀ B, B0 ⊆ B → (∑ b ∈ B, (g b : ℝ) = 68*j - 24*p) ∧
        (∑ b ∈ B, if X b = 0 then (g b : ℝ) else 0) + (w-1)*o + (w+5) * cost A T ≤ t*(2*w*j + 43*j - 15*p) + (w+5)*K := by
  have hta : 0 < ta := by unfold ta; norm_num
  have hr := ratio_pos (12*j)
  obtain ⟨As, γ, O, N, a1, a2, a3, a4, a5, a6, a7, a8⟩ := adapt (A := A) hta (12*j) T (ta/5/ratio (12*j)) (ta/5) (by positivity) (by field_simp; exact le_rfl) le_rfl
  have hγ : 0 < γ := lt_of_lt_of_le (by positivity) a2
  -- mark `12 p` of the adaptive items, all openers among them
  have oc : O.card + N.card = 12*j := by rw [← Multiset.card_add, ← a4, Multiset.coe_card, a1]
  obtain ⟨p, hp⟩ : ∃ p, p = (O.card + 11)/12 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, j = p + q := ⟨j - p, by omega⟩
  obtain ⟨N1, N2, hN, hN1⟩ := split_card (12*p - O.card) N (by omega)
  have hN2 : N2.card = 12*q := by
    have := congrArg Multiset.card hN; rw [Multiset.card_add] at this; omega
  have hO : (O + N1).card = 12*p := by rw [Multiset.card_add, hN1]; omega
  have asA : ∀ a ∈ (As : Multiset ℝ), a ≤ (1+2*ta)/7 := fun a ha => (a7 a (Multiset.mem_coe.1 ha)).2
  have mkA : ∀ a ∈ O + N1, a ≤ (1+2*ta)/7 := fun a ha => asA a (by
    rw [a4, hN, ← add_assoc]; exact Multiset.mem_add.2 (Or.inl ha))
  have umA : ∀ a ∈ N2, a ≤ (1+ta+γ/5)/7 := fun a ha => a6 a (by rw [hN]; exact Multiset.mem_add.2 (Or.inr ha))
  -- the later items
  obtain ⟨s1, e1⟩ : ∃ x, x = (1+2*ta)/2 := ⟨_, rfl⟩
  obtain ⟨s2, e2⟩ : ∃ x, x = (1+ta)/3 := ⟨_, rfl⟩
  obtain ⟨s3, e3⟩ : ∃ x, x = (1+ta)/2 := ⟨_, rfl⟩
  obtain ⟨D, e4⟩ : ∃ x, x = (5-2*ta-3*γ)/14 := ⟨_, rfl⟩
  obtain ⟨E, e5⟩ : ∃ x, x = (7+γ)/14 := ⟨_, rfl⟩
  have tn : ta = 1/10^12 := rfl
  have z1 : Sizes (List.replicate (4*j) s1) := sizes_rep (by rw [e1]; linarith) (by rw [e1, tn]; norm_num)
  have z2 : Sizes (List.replicate (12*j) s2) := sizes_rep (by rw [e2]; linarith) (by rw [e2, tn]; norm_num)
  have z3 : Sizes (List.replicate (12*j) s3) := sizes_rep (by rw [e3]; linarith) (by rw [e3, tn]; norm_num)
  have z4 : Sizes (List.replicate (14*q) D) := sizes_rep (by rw [e4]; linarith) (by rw [e4]; linarith)
  have z5 : Sizes (List.replicate (4*p+14*q) E) := sizes_rep (by rw [e5]; linarith) (by rw [e5]; linarith)
  have zA : Sizes As := fun x hx => ⟨by have := (a7 x hx).1; linarith, by have := (a7 x hx).2; linarith⟩
  have zH : Sizes (T ++ As) := hT.append zA
  -- offline packings
  have sG : ∀ n : ℕ, (n • G).sum = n * G.sum := fun n => by rw [Multiset.sum_nsmul, nsmul_eq_mul]
  have sS : ∀ (n : ℕ) (x : ℝ), (n • ({x} : Multiset ℝ)).sum = n * x := fun n x => by rw [Multiset.sum_nsmul, nsmul_eq_mul, Multiset.sum_singleton]
  have F0 : Fits ((T ++ As : List ℝ) : Multiset ℝ) (2*j) := by
    have := fits_group (α := (1+2*ta)/7) (t := 6 • G) (k := 6) (by rw [sG]; push_cast; linarith) (2*j) (As : Multiset ℝ) (by rw [Multiset.coe_card, a1]; ring) asA
    convert this using 1
    rw [← Multiset.coe_add, hG]; module
  have F1 : Fits ((T ++ As ++ List.replicate (4*j) s1 : List ℝ) : Multiset ℝ) (4*j) := by
    have := fits_group (α := (1+2*ta)/7) (t := 3 • G + {s1}) (k := 3) (by rw [Multiset.sum_add, sG, Multiset.sum_singleton, e1]; push_cast; linarith) (4*j) (As : Multiset ℝ) (by rw [Multiset.coe_card, a1]; ring) asA
    convert this using 1
    rw [← Multiset.coe_add, ← Multiset.coe_add, hG, coe_rep]; module
  have F2 : Fits ((T ++ As ++ List.replicate (12*j) s2 : List ℝ) : Multiset ℝ) (6*j) := by
    have := fits_group (α := (1+2*ta)/7) (t := 2 • G + 2 • {s2}) (k := 2) (by rw [Multiset.sum_add, sG, sS, e2]; push_cast; linarith) (6*j) (As : Multiset ℝ) (by rw [Multiset.coe_card, a1]; ring) asA
    convert this using 1
    rw [← Multiset.coe_add, ← Multiset.coe_add, hG, coe_rep]; module
  have F3 : Fits ((T ++ As ++ List.replicate (12*j) s2 ++ List.replicate (12*j) s3 : List ℝ) : Multiset ℝ) (12*j) := by
    have := fits_group (α := (1+2*ta)/7) (t := G + {s2} + {s3}) (k := 1) (by rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_singleton, e2, e3]; push_cast; linarith) (12*j) (As : Multiset ℝ) (by rw [Multiset.coe_card, a1]; ring) asA
    convert this using 1
    rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, hG, coe_rep, coe_rep]; module
  have F4 : Fits ((T ++ As ++ List.replicate (14*q) D : List ℝ) : Multiset ℝ) (2*p + 6*q + q) := by
    have f1 := fits_group (α := (1+2*ta)/7) (t := 6 • G) (k := 6) (by rw [sG]; push_cast; linarith) (2*p) (O + N1) (by rw [hO]; ring) mkA
    have f2 := fits_group (α := (1+ta+γ/5)/7) (t := 2 • {D}) (k := 2) (by rw [sS, e4]; push_cast; linarith) (6*q) N2 (by rw [hN2]; ring) umA
    have f3 := fits_group (α := 0) (t := 12 • G + 2 • {D}) (k := 0) (by rw [Multiset.sum_add, sG, sS, e4]; push_cast; linarith) q 0 (by simp) (by simp)
    convert (f1.add f2).add f3 using 1
    rw [← Multiset.coe_add, ← Multiset.coe_add, hG, a4, hN, coe_rep, hq]; module
  have F5 : Fits ((T ++ As ++ List.replicate (14*q) D ++ List.replicate (4*p+14*q) E : List ℝ) : Multiset ℝ) (4*p + 12*q + 2*q) := by
    have f1 := fits_group (α := (1+2*ta)/7) (t := 3 • G + {E}) (k := 3) (by rw [Multiset.sum_add, sG, Multiset.sum_singleton, e5]; push_cast; linarith) (4*p) (O + N1) (by rw [hO]; ring) mkA
    have f2 := fits_group (α := (1+ta+γ/5)/7) (t := {D} + {E}) (k := 1) (by rw [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_singleton, e4, e5]; push_cast; linarith) (12*q) N2 (by rw [hN2]; ring) umA
    have f3 := fits_group (α := 0) (t := 6 • G + {D} + {E}) (k := 0) (by rw [Multiset.sum_add, Multiset.sum_add, sG, Multiset.sum_singleton, Multiset.sum_singleton, e4, e5]; push_cast; linarith) (2*q) 0 (by simp) (by simp)
    convert (f1.add f2).add f3 using 1
    rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, hG, a4, hN, coe_rep, coe_rep, hq]; module
  have k0 := hK _ _ zH F0
  have k1 := hK _ _ (zH.append z1) F1
  have k2 := hK _ _ (zH.append z2) F2
  have k3 := hK _ _ ((zH.append z2).append z3) F3
  have k4 := hK _ _ (zH.append z4) F4
  have k5 := hK _ _ ((zH.append z4).append z5) F5
  -- the placements
  obtain ⟨LA, hLA⟩ : ∃ L, L = place A T As := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L, L = place A (T ++ As) (List.replicate (4*j) s1) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L, L = place A (T ++ As) (List.replicate (12*j) s2) := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ L, L = place A (T ++ As ++ List.replicate (12*j) s2) (List.replicate (12*j) s3) := ⟨_, rfl⟩
  obtain ⟨L4, hL4⟩ : ∃ L, L = place A (T ++ As) (List.replicate (14*q) D) := ⟨_, rfl⟩
  obtain ⟨L5, hL5⟩ : ∃ L, L = place A (T ++ As ++ List.replicate (14*q) D) (List.replicate (4*p+14*q) E) := ⟨_, rfl⟩
  have r0 : run A (T ++ As) = run A T ++ LA := by rw [run_append, hLA]
  have r1 : run A (T ++ As ++ List.replicate (4*j) s1) = run A T ++ LA ++ L1 := by rw [run_append, r0, hL1]
  have r2 : run A (T ++ As ++ List.replicate (12*j) s2) = run A T ++ LA ++ L2 := by rw [run_append, r0, hL2]
  have r3 : run A (T ++ As ++ List.replicate (12*j) s2 ++ List.replicate (12*j) s3) = run A T ++ LA ++ L2 ++ L3 := by rw [run_append, r2, hL3]
  have r4 : run A (T ++ As ++ List.replicate (14*q) D) = run A T ++ LA ++ L4 := by rw [run_append, r0, hL4]
  have r5 : run A (T ++ As ++ List.replicate (14*q) D ++ List.replicate (4*p+14*q) E) = run A T ++ LA ++ L4 ++ L5 := by rw [run_append, r4, hL5]
  have hBin : ∀ b, Bin γ (load b (run A T)) (load b LA) (X b) (cnt b LA) (cnt b L1) (cnt b L2) (cnt b L3) (cnt b L4) (cnt b L5) := by
    intro b
    have v1 := hA _ (zH.append z1) b
    have v3 := hA _ ((zH.append z2).append z3) b
    have v5 := hA _ ((zH.append z4).append z5) b
    rw [r1, load_append, load_append] at v1
    rw [r3, load_append, load_append, load_append] at v3
    rw [r5, load_append, load_append, load_append] at v5
    have l1 : s1 * cnt b L1 ≤ load b L1 := by rw [hL1]; exact load_rep
    have l2 : s2 * cnt b L2 ≤ load b L2 := by rw [hL2]; exact load_rep
    have l3 : s3 * cnt b L3 ≤ load b L3 := by rw [hL3]; exact load_rep
    have l4 : D * cnt b L4 ≤ load b L4 := by rw [hL4]; exact load_rep
    have l5 : E * cnt b L5 ≤ load b L5 := by rw [hL5]; exact load_rep
    refine ⟨hγ, a3, h1 b, ?_, ?_, ?_, ?_⟩
    · rw [hLA]; exact load_place fun x hx => (a7 x hx).1
    · rw [← e1]; linarith
    · rw [← e2, ← e3]; linarith
    · rw [← e4, ← e5]; linarith
  have n0 : ∀ b, 0 ≤ load b (run A T) := fun b => load_nonneg hT
  have nA : ∀ b, 0 ≤ load b LA := fun b => by rw [hLA]; exact load_nonneg zA
  refine ⟨fun b => cnt b LA + cnt b L1 + cnt b L2 + cnt b L3 + cnt b L4 + cnt b L5, O.card, p,
    used (run A T) ∪ used LA ∪ used L1 ∪ used L2 ∪ used L3 ∪ used L4 ∪ used L5, by omega, by omega, fun b => (hBin b).seven, fun b hz hX => (hBin b).strict hX (h2 b hz), ?_⟩
  intro B hB
  simp only [union_subset_iff] at hB
  obtain ⟨⟨⟨⟨⟨⟨uT, uA⟩, u1⟩, u2⟩, u3⟩, u4⟩, u5⟩ := hB
  constructor
  · have : ∑ b ∈ B, (cnt b LA + cnt b L1 + cnt b L2 + cnt b L3 + cnt b L4 + cnt b L5) = 12*j + 4*j + 12*j + 12*j + 14*q + (4*p+14*q) := by
      simp only [sum_add_distrib]
      rw [sum_cnt uA, sum_cnt u1, sum_cnt u2, sum_cnt u3, sum_cnt u4, sum_cnt u5, hLA, hL1, hL2, hL3, hL4, hL5]
      simp only [place_length, List.length_replicate, a1]
    have h' : ∑ b ∈ B, ((cnt b LA + cnt b L1 + cnt b L2 + cnt b L3 + cnt b L4 + cnt b L5 : ℕ) : ℝ) = ((12*j + 4*j + 12*j + 12*j + 14*q + (4*p+14*q) : ℕ) : ℝ) := by
      rw [← this]; push_cast; rfl
    rw [h', hq]; push_cast; ring
  · have oE : (O.card : ℝ) = ∑ b ∈ B, if cnt b (run A T) = 0 ∧ 0 < cnt b LA then (1:ℝ) else 0 := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, a5, ← hLA]
      congr 2; ext b
      rw [mem_filter, mem_sdiff, mem_used, mem_used]
      constructor
      · rintro ⟨x1, x2⟩; exact ⟨uA (mem_used.2 x1), by omega, x1⟩
      · rintro ⟨_, x1, x2⟩; exact ⟨x2, by omega⟩
    have cT := cost_eq (A := A) (l := T) (B := B) uT
    have c0 := cost_eq (A := A) (l := T ++ As) (B := B) (by rw [r0, used_append]; exact union_subset uT uA)
    have c1 := cost_eq (B := B) (by rw [r1, used_append, used_append]; exact union_subset (union_subset uT uA) u1)
    have c2 := cost_eq (B := B) (by rw [r2, used_append, used_append]; exact union_subset (union_subset uT uA) u2)
    have c3 := cost_eq (B := B) (by rw [r3, used_append, used_append, used_append]; exact union_subset (union_subset (union_subset uT uA) u2) u3)
    have c4 := cost_eq (B := B) (by rw [r4, used_append, used_append]; exact union_subset (union_subset uT uA) u4)
    have c5 := cost_eq (B := B) (by rw [r5, used_append, used_append, used_append]; exact union_subset (union_subset (union_subset uT uA) u4) u5)
    have main : (∑ b ∈ B, if X b = 0 then ((cnt b LA + cnt b L1 + cnt b L2 + cnt b L3 + cnt b L4 + cnt b L5 : ℕ) : ℝ) else 0) + (w-1)*O.card + (w+5) * cost A T ≤
        w * cost A (T ++ As) + cost A (T ++ As ++ List.replicate (4*j) s1) + cost A (T ++ As ++ List.replicate (12*j) s2)
          + cost A (T ++ As ++ List.replicate (12*j) s2 ++ List.replicate (12*j) s3) + cost A (T ++ As ++ List.replicate (14*q) D)
          + cost A (T ++ As ++ List.replicate (14*q) D ++ List.replicate (4*p+14*q) E) := by
      rw [oE, cT, c0, c1, c2, c3, c4, c5, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun b _ => ?_
      have := pointwise (w := w) (x := cnt b (run A T)) (hBin b) (h3 b) (n0 b) (nA b) (fun x0 xa => by
        rw [hLA]; refine a8 b ?_
        rw [mem_sdiff, mem_used, mem_used, ← hLA]; exact ⟨xa, by omega⟩) hw
      rw [r0, r1, r2, r3, r4, r5]
      simp only [cnt_append]
      simpa only [add_assoc] using this
    have hqr : (j:ℝ) = p + q := by rw [hq]; push_cast; ring
    have := mul_le_mul_of_nonneg_left k0 hw
    push_cast at k0 k1 k2 k3 k4 k5 this
    refine main.trans ?_
    rw [hqr] at *
    linarith
end OnlineBinPacking
