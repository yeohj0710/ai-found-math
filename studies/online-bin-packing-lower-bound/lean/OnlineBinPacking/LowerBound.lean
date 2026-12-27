import OnlineBinPacking.Exit

/-! The two exits together and the theorem (sections 2, 8, 9 and 10). -/

open Finset
set_option linter.all false
namespace OnlineBinPacking
variable {A : Alg}

/-- one bin over both exits -/
lemma both {u v w g1 g0 : ℕ} (a1 : (u + 42*v) + 1806*g1 ≤ 12642) (a0 : (u + 42*v + 258*w) + 1806*g0 ≤ 12642)
    (b1 : u = 0 → 0 < u + 42*v → (u + 42*v) + 1806*g1 < 12642) (b0 : u = 0 → 0 < u + 42*v + 258*w → (u + 42*v + 258*w) + 1806*g0 < 12642) :
    (u:ℝ)/42 + v + 6*w + g1 + 42*g0 ≤ (if 0 < u then 1 else 0) + 12 * (if 0 < u + v then 1 else 0) + 288 * (if 0 < u + v + w then 1 else 0)
      + (if u + 42*v = 0 then (g1:ℝ) else 0) + 42 * (if u + 42*v + 258*w = 0 then (g0:ℝ) else 0) := by
  have p1 : (0:ℝ) ≤ g1 := Nat.cast_nonneg _
  have p0 : (0:ℝ) ≤ g0 := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu
    rcases Nat.eq_zero_or_pos v with hv | hv
    · subst hv
      rcases Nat.eq_zero_or_pos w with hw | hw
      · subst hw; norm_num
      · have h := b0 rfl (by omega)
        have h2 : 6*w + 42*g0 ≤ 288 := by omega
        have h3 : 6*(w:ℝ) + 42*g0 ≤ 288 := by exact_mod_cast h2
        have e1 : ¬ (0 + 42*0 + 258*w = 0) := by omega
        have e2 : 0 < 0 + 0 + w := by omega
        simp only [e1, e2, if_true, if_false]; norm_num
        linarith
    · have h1 := b1 rfl (by omega)
      have h0 := b0 rfl (by omega)
      have h2 : v + 6*w + g1 + 42*g0 ≤ 300 := by omega
      have h3 : (v:ℝ) + 6*w + g1 + 42*g0 ≤ 300 := by exact_mod_cast h2
      have e1 : ¬ (0 + 42*v = 0) := by omega
      have e2 : ¬ (0 + 42*v + 258*w = 0) := by omega
      have e3 : 0 < 0 + v := by omega
      have e4 : 0 < 0 + v + w := by omega
      simp only [e1, e2, e3, e4, if_true, if_false]; norm_num
      linarith
  · have h1 : ((u:ℝ) + 42*v) + 1806*g1 ≤ 12642 := by exact_mod_cast a1
    have h0 : ((u:ℝ) + 42*v + 258*w) + 1806*g0 ≤ 12642 := by exact_mod_cast a0
    have e1 : ¬ (u + 42*v = 0) := by omega
    have e2 : ¬ (u + 42*v + 258*w = 0) := by omega
    have e3 : 0 < u + v := by omega
    have e4 : 0 < u + v + w := by omega
    simp only [e1, e2, e3, e4, hu, if_true, if_false]
    linarith

lemma fits_mult {t : Multiset ℝ} (ht : t.sum ≤ 1) (m : ℕ) : Fits (m • t) m := by
  have := fits_group (α := 0) (t := t) (k := 0) (by simpa using ht) m 0 (by simp) (by simp)
  simpa using this

/-- **Main step.** No bound `cost ≤ 1.5427845 * m + K` for all inputs that fit into `m` bins. -/
theorem no_bound (hA : Valid A) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ l m, Sizes l → Fits (l : Multiset ℝ) m → (cost A l : ℝ) ≤ 1.5427845*m + K) : False := by
  have tn : ta = 1/10^12 := rfl
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (301*K + 40)*14 < n := exists_nat_gt _
  obtain ⟨N, hN⟩ : ∃ N, N = 25284*n := ⟨_, rfl⟩
  obtain ⟨sU, eU⟩ : ∃ x, x = 1/12642 - 10*ta := ⟨_, rfl⟩
  obtain ⟨sV, eV⟩ : ∃ x, x = (1+28*ta)/301 := ⟨_, rfl⟩
  obtain ⟨sW, eW⟩ : ∃ x, x = (1+28*ta)/49 := ⟨_, rfl⟩
  have zU : Sizes (List.replicate N sU) := sizes_rep (by rw [eU, tn]; norm_num) (by rw [eU, tn]; norm_num)
  have zV : Sizes (List.replicate N sV) := sizes_rep (by rw [eV, tn]; norm_num) (by rw [eV, tn]; norm_num)
  have zW : Sizes (List.replicate N sW) := sizes_rep (by rw [eW, tn]; norm_num) (by rw [eW, tn]; norm_num)
  obtain ⟨T1, hT1⟩ : ∃ T, T = List.replicate N sU ++ List.replicate N sV := ⟨_, rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T, T = T1 ++ List.replicate N sW := ⟨_, rfl⟩
  have z1 : Sizes T1 := by rw [hT1]; exact zU.append zV
  have z0 : Sizes T0 := by rw [hT0]; exact z1.append zW
  obtain ⟨LU, hLU⟩ : ∃ L, L = run A (List.replicate N sU) := ⟨_, rfl⟩
  obtain ⟨LV, hLV⟩ : ∃ L, L = place A (List.replicate N sU) (List.replicate N sV) := ⟨_, rfl⟩
  obtain ⟨LW, hLW⟩ : ∃ L, L = place A T1 (List.replicate N sW) := ⟨_, rfl⟩
  have r1 : run A T1 = LU ++ LV := by rw [hT1, run_append, hLU, hLV]
  have r0 : run A T0 = LU ++ LV ++ LW := by rw [hT0, run_append, r1, hLW]
  have lU : ∀ b, sU * cnt b LU ≤ load b LU := fun b => by rw [hLU]; exact load_rep
  have lV : ∀ b, sV * cnt b LV ≤ load b LV := fun b => by rw [hLV]; exact load_rep
  have lW : ∀ b, sW * cnt b LW ≤ load b LW := fun b => by rw [hLW]; exact load_rep
  have uB : ∀ b, (cnt b LU : ℝ) ≤ 12642 := by
    intro b
    have h1 := hA _ zU b
    rw [← hLU] at h1
    have h2 := lU b
    have : cnt b LU ≤ 12642 := by
      by_contra hc
      have h3 : (12643:ℝ) ≤ cnt b LU := by exact_mod_cast (by omega : 12643 ≤ cnt b LU)
      rw [eU, tn] at h2; linarith
    exact_mod_cast this
  -- the two exits
  obtain ⟨g1, o1, p1, B1, x1, x2, x3, x4, x5⟩ := exit hA (t := 1.5427845) (w := 1.071519375) (K := K) (by norm_num) z1 (G := 7 • {sU} + 7 • {sV}) (j := 301*n)
    (by rw [hT1, ← Multiset.coe_add, coe_rep, coe_rep, hN]; module)
    (by rw [Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_nsmul, Multiset.sum_singleton, Multiset.sum_singleton, eU, eV, tn]; norm_num)
    (X := fun b => cnt b LU + 42 * cnt b LV) (Z := fun b => cnt b LU = 0)
    (by
      intro b; rw [r1, load_append]
      have := lU b; have := lV b; have := uB b
      have : (0:ℝ) ≤ cnt b LV := Nat.cast_nonneg _
      rw [eU, tn] at *; rw [eV, tn] at *; push_cast; linarith)
    (by
      intro b hb; rw [r1, load_append]
      have := lU b; have := lV b
      rw [hb] at *; rw [eV, tn] at *; push_cast at *; linarith)
    (by intro b; rw [r1, cnt_append]; constructor <;> intro h <;> omega) hK
  obtain ⟨g0, o0, p0, B0, y1, y2, y3, y4, y5⟩ := exit hA (t := 1.5427845) (w := 1.071519375) (K := K) (by norm_num) z0 (G := {sU} + {sV} + {sW}) (j := 2107*n)
    (by rw [hT0, hT1, ← Multiset.coe_add, ← Multiset.coe_add, coe_rep, coe_rep, coe_rep, hN]; module)
    (by rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_singleton, Multiset.sum_singleton, eU, eV, eW, tn]; norm_num)
    (X := fun b => cnt b LU + 42 * cnt b LV + 258 * cnt b LW) (Z := fun b => cnt b LU = 0)
    (by
      intro b; rw [r0, load_append, load_append]
      have := lU b; have := lV b; have := lW b; have := uB b
      have : (0:ℝ) ≤ cnt b LV := Nat.cast_nonneg _
      have : (0:ℝ) ≤ cnt b LW := Nat.cast_nonneg _
      rw [eU, tn] at *; rw [eV, tn] at *; rw [eW, tn] at *; push_cast; linarith)
    (by
      intro b hb; rw [r0, load_append, load_append]
      have := lU b; have := lV b; have := lW b
      rw [hb] at *; rw [eV, tn] at *; rw [eW, tn] at *; push_cast at *; linarith)
    (by intro b; rw [r0, cnt_append, cnt_append]; constructor <;> intro h <;> omega) hK
  -- the stops before the adaptive stage
  have kU := hK _ (2*n) zU (by
    have := fits_mult (t := 12642 • {sU}) (by rw [Multiset.sum_nsmul, Multiset.sum_singleton, eU, tn]; norm_num) (2*n)
    convert this using 1
    rw [coe_rep, hN]; module)
  have kV := hK _ (86*n) z1 (by
    have := fits_mult (t := 294 • {sU} + 294 • {sV}) (by rw [Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_nsmul, Multiset.sum_singleton, Multiset.sum_singleton, eU, eV, tn]; norm_num) (86*n)
    convert this using 1
    rw [hT1, ← Multiset.coe_add, coe_rep, coe_rep, hN]; module)
  have kW := hK _ (602*n) z0 (by
    have := fits_mult (t := 42 • {sU} + 42 • {sV} + 42 • {sW}) (by
      rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_nsmul, Multiset.sum_nsmul, Multiset.sum_singleton, Multiset.sum_singleton, Multiset.sum_singleton, eU, eV, eW, tn]; norm_num) (602*n)
    convert this using 1
    rw [hT0, hT1, ← Multiset.coe_add, ← Multiset.coe_add, coe_rep, coe_rep, coe_rep, hN]; module)
  -- sum over all bins
  obtain ⟨B, hB⟩ : ∃ B, B = B1 ∪ B0 ∪ used LU ∪ used LV ∪ used LW := ⟨_, rfl⟩
  have i1 : B1 ⊆ B := by rw [hB]; intro x hx; simp [hx]
  have i0 : B0 ⊆ B := by rw [hB]; intro x hx; simp [hx]
  have iU : used LU ⊆ B := by rw [hB]; intro x hx; simp [hx]
  have iV : used LV ⊆ B := by rw [hB]; intro x hx; simp [hx]
  have iW : used LW ⊆ B := by rw [hB]; intro x hx; simp [hx]
  obtain ⟨t1, t2⟩ := x5 B i1
  obtain ⟨t3, t4⟩ := y5 B i0
  have cU := cost_eq (A := A) (l := List.replicate N sU) (B := B) (by rw [← hLU]; exact iU)
  have cV := cost_eq (A := A) (l := T1) (B := B) (by rw [r1, used_append]; exact union_subset iU iV)
  have cW := cost_eq (A := A) (l := T0) (B := B) (by rw [r0, used_append, used_append]; exact union_subset (union_subset iU iV) iW)
  have sU' : ∑ b ∈ B, (cnt b LU : ℝ) = N := by
    have := sum_cnt iU; rw [hLU, run, place_length, List.length_replicate, ← run, ← hLU] at this; exact_mod_cast this
  have sV' : ∑ b ∈ B, (cnt b LV : ℝ) = N := by
    have := sum_cnt iV; rw [hLV, place_length, List.length_replicate, ← hLV] at this; exact_mod_cast this
  have sW' : ∑ b ∈ B, (cnt b LW : ℝ) = N := by
    have := sum_cnt iW; rw [hLW, place_length, List.length_replicate, ← hLW] at this; exact_mod_cast this
  have key : (N:ℝ)/42 + N + 6*N + ∑ b ∈ B, (g1 b : ℝ) + 42 * ∑ b ∈ B, (g0 b : ℝ) ≤
      cost A (List.replicate N sU) + 12 * cost A T1 + 288 * cost A T0 + (∑ b ∈ B, if cnt b LU + 42 * cnt b LV = 0 then (g1 b : ℝ) else 0)
        + 42 * (∑ b ∈ B, if cnt b LU + 42 * cnt b LV + 258 * cnt b LW = 0 then (g0 b : ℝ) else 0) := by
    have e : (N:ℝ)/42 + N + 6*N = (∑ b ∈ B, (cnt b LU : ℝ))/42 + ∑ b ∈ B, (cnt b LV : ℝ) + 6 * ∑ b ∈ B, (cnt b LW : ℝ) := by rw [sU', sV', sW']
    rw [e, cU, cV, cW, sum_div, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    have := both (x3 b) (y3 b) (x4 b) (y4 b)
    rw [← hLU, r1, r0]
    simp only [cnt_append]
    exact this
  have o1' : (12*p1 : ℝ) ≤ o1 + 11 := by exact_mod_cast x2
  have o0' : (12*p0 : ℝ) ≤ o0 + 11 := by exact_mod_cast y2
  have hN' : (N:ℝ) = 25284*n := by rw [hN]; push_cast; ring
  rw [t1, t3, hN'] at key
  push_cast at *
  linarith

/-- **Theorem.** Every deterministic online algorithm that never overfills a bin has, for every constant `K`, an input on which it uses
more than `1.5427845 * OPT + K` bins. -/
theorem online_lower_bound (hA : Valid A) (K : ℝ) : ∃ l, Sizes l ∧ 1.5427845 * (OPT l : ℝ) + K < cost A l := by
  by_contra hcon
  push Not at hcon
  refine no_bound hA (le_max_right K 0) fun l m hl hm => ?_
  have h1 := hcon l hl
  have h2 : (OPT l : ℝ) ≤ m := by exact_mod_cast OPT_le hm
  have := le_max_left K 0
  linarith

/-- The asymptotic competitive ratio of an online algorithm for bin packing is at least `1.5427845`. -/
theorem ratio_ge (hA : Valid A) {r K : ℝ} (h : ∀ l, Sizes l → (cost A l : ℝ) ≤ r * OPT l + K) : 1.5427845 ≤ r := by
  by_contra hr
  push Not at hr
  obtain ⟨l, hl, h1⟩ := online_lower_bound hA K
  have h2 := h l hl
  have h3 : r * (OPT l : ℝ) ≤ 1.5427845 * OPT l := mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg _)
  linarith

/-! two checks of the definitions -/
/-- `OPT` is attained -/
theorem OPT_spec {l : List ℝ} (hl : Sizes l) : Fits (l : Multiset ℝ) (OPT l) := by
  refine Nat.sInf_mem (s := {m | Fits (l : Multiset ℝ) m}) ⟨l.length, ?_⟩
  refine ⟨(l : Multiset ℝ).map fun x => {x}, by simp, ?_, ?_⟩
  · induction l with
    | nil => rfl
    | cons x l ih =>
      have := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      rw [← Multiset.cons_coe, Multiset.map_cons, Multiset.join_cons, this]; simp
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ht
    simpa using (hl x (Multiset.mem_coe.1 hx)).2
/-- there are valid algorithms: a new bin for every item -/
theorem valid_exists : Valid (fun l => l.length) := by
  have h : ∀ (S P : List ℝ), Sizes S → ∀ b, load b (place (fun l => l.length) P S) ≤ if P.length < b then 1 else 0 := by
    intro S
    induction S with
    | nil => intro P _ b; simp only [place, load]; split_ifs <;> norm_num
    | cons x S ih =>
      intro P hS b
      have h1 := ih (P ++ [x]) (fun y hy => hS y (List.mem_cons_of_mem _ hy)) b
      have hx := (hS x List.mem_cons_self).2
      simp only [place, load, List.length_append, List.length_singleton] at h1 ⊢
      by_cases e : P.length + 1 = b
      · rw [if_neg (by omega)] at h1; rw [if_pos e, if_pos (by omega)]; linarith
      · rw [if_neg e]
        by_cases e2 : P.length < b
        · rw [if_pos (by omega)] at h1; rw [if_pos e2]; linarith
        · rw [if_neg (by omega)] at h1; rw [if_neg e2]; linarith
  intro l hl b
  refine (h l [] hl b).trans ?_
  split_ifs <;> norm_num
end OnlineBinPacking
