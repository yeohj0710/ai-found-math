import Grammar.Params

/-! # The program is correct and its grammars are small -/

open Classical

namespace Grammar.Parts

theorem mex_le (D : Data ℕ) (j : ℕ) (X : List (ℕ × ℕ)) : mex D j X ≤ D.n := by
  unfold mex
  refine Finset.sup_le fun k hk => ?_
  have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
  simp only [id]; omega

theorem run_app (C0 : ℕ) (L L' : List (List ℕ × List (List ℕ))) (S : St) : run C0 (L ++ L') S = run C0 L' (run C0 L S) := by
  unfold run; rw [List.foldl_append]

/-- the commands of the program run through the stages -/
theorem run_sts {T h : List ℕ} {P J b V K : ℕ} {m : ℕ → ℕ} {D : Data ℕ} {hD : Scaled D} (hT : Text D T)
    (hs : Spec D hD b V K m (tblB (2 ^ 14) T T.length h b K) (fun v => cobB T T.length h b (m v) v))
    (hV : vB P J T.length b = V) (hKB : kB P b = K) (hK : 2 ≤ K) (hm : ∀ v < V, kB P (b * (v + 2)) = m v)
    (hP : T.length ≤ P) (hP1 : 1 ≤ P) :
    run 1300 (cmdsB (2 ^ 14) T T.length P J h b) [] =
      sts K (tblB (2 ^ 14) T T.length h b K) (fun v => cobB T T.length h b (m v) v) V := by
  unfold cmdsB
  rw [hV, hKB]
  have key : ∀ v ≤ V, run 1300 ((List.range v).flatMap fun v =>
      (tblB (2 ^ 14) T T.length h b K v).flatMap (tcB P K) ++ cobB T T.length h b (kB P (b * (v + 2))) v) [] =
      sts K (tblB (2 ^ 14) T T.length h b K) (fun v => cobB T T.length h b (m v) v) v := by
    intro v
    induction v with
    | zero => intro _; rfl
    | succ v ih =>
      intro hv
      rw [List.range_succ, List.flatMap_append, run_app, ih (by omega), sts_succ]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [run_app, hm v (by omega)]
      congr 2
      refine List.flatMap_congr fun x hx => tcB_eq hP1 (by omega) fun i hi => ?_
      obtain ⟨p, p1, -, -, -, p5⟩ := hs.t1 v (by omega) x hx
      have h0 : 2 ^ 14 ≤ mex D p.1 p.2 := ((mem_pairs hD).1 p1).2.2
      have h1 : K ^ i ≤ mex D p.1 p.2 :=
        (Nat.pow_le_pow_right (by omega) (show i ≤ Nat.log K (mex D p.1 p.2) by omega)).trans
          (Nat.pow_log_le_self K (by omega))
      have h2 := mex_le D p.1 p.2
      rw [hT.1] at h2; omega
  exact key V le_rfl

theorem sts_ok {b V K : ℕ} {m : ℕ → ℕ} {D : Data ℕ} {hD : Scaled D} {tb : ℕ → List (List ℕ × ℕ)}
    {co : ℕ → List (List ℕ × List (List ℕ))} (hs : Spec D hD b V K m tb co) (hK : 1 ≤ K) :
    ∀ v ≤ V, Ok (sts K tb co v) := by
  intro v
  induction v with
  | zero => intro _ i x hx; simp [sts] at hx
  | succ v ih =>
    intro hv
    have hv' : v < V := by omega
    rw [sts_succ]
    refine run_ok (fun c hc => ?_) (run_ok (fun c hc => ?_) (ih (by omega)))
    · obtain ⟨x, l, hb, h0, hn, e, c1, c2⟩ := hs.c1 v hv' c hc
      have hl := hb.1
      refine ⟨by rw [e]; intro h; have := congrArg List.length h; simp at this; omega, fun p hp => ?_⟩
      by_cases hm : l ≤ m v
      · obtain ⟨y, y', -, -, h1, -, -, rfl⟩ := ((c1 hm).1 p).1 hp
        intro h; have := congrArg List.length h; simp at this; omega
      · rw [c2 hm] at hp; simp at hp
    · obtain ⟨x, hx, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨p, p1, -, p3, p4, -⟩ := hs.t1 v hv' x hx
      obtain ⟨-, ⟨y, l, hw, e⟩, -⟩ := (mem_pairs hD).1 p1
      have hx0 : x.1 ≠ [] := by
        rw [p3, ← e]; intro h
        have := congrArg List.length h
        simp [lab] at this; have := hw.2.2.1; omega
      obtain ⟨a, i, a1, -, -, e2⟩ := (tcmds_words hK x p4 c.1).1 (List.mem_map_of_mem hc)
      constructor
      · rw [e2]; intro h
        have h1 : 0 < a * K ^ i := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
        have := congrArg List.length h
        have h3 : (Grammar.pw x.1 (a * K ^ i)).length = a * K ^ i * x.1.length := by
          unfold Grammar.pw; rw [List.length_flatten]; simp
        rw [h3, List.length_nil] at this
        have h2 := Nat.mul_pos h1 (List.length_pos_iff.2 hx0)
        omega
      · have : c.2 = [] := by
          unfold tcmds at hc
          rcases List.mem_cons.1 hc with rfl | hc
          · rfl
          · obtain ⟨i, -, hc⟩ := List.mem_flatMap.1 hc
            obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
            rfl
        rw [this]; simp

theorem minG_spec (l : List (List (List (ℕ ⊕ ℕ)))) (G : List (List (ℕ ⊕ ℕ))) :
    (minG G l = G ∨ minG G l ∈ l) ∧ szB (minG G l) ≤ szB G ∧ ∀ x ∈ l, szB (minG G l) ≤ szB x := by
  induction l generalizing G with
  | nil => exact ⟨Or.inl rfl, le_rfl, by simp⟩
  | cons x l ih =>
    unfold minG at ih ⊢
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (cond (decide (szB x < szB G)) x G)
    have h4 : szB (cond (decide (szB x < szB G)) x G) ≤ szB G ∧ szB (cond (decide (szB x < szB G)) x G) ≤ szB x := by
      by_cases h : szB x < szB G
      · rw [decide_eq_true h]; exact ⟨h.le, le_rfl⟩
      · rw [decide_eq_false h]; exact ⟨le_rfl, not_lt.1 h⟩
    refine ⟨?_, h2.trans h4.1, fun y hy => ?_⟩
    · rcases h1 with h1 | h1
      · rw [h1]
        cases decide (szB x < szB G)
        · exact Or.inl rfl
        · exact Or.inr (by simp)
      · exact Or.inr (List.mem_cons_of_mem _ h1)
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact h2.trans h4.2
      · exact h3 y hy

theorem prog_spec : ∃ (cP cM cZ : ℕ) (C : ℝ), 0 < C ∧ ∀ T : List ℕ, T ≠ [] →
    Generates (prog 1300 (2 ^ 14) cP cM cZ T) T ∧ Bd T C (size (prog 1300 (2 ^ 14) cP cM cZ T)) := by
  obtain ⟨Cs, hCs, hser⟩ := series
  obtain ⟨cZ, cM, hw⟩ := weights Cs hCs
  obtain ⟨C, hC, hmaster⟩ := master2 (600 * Cs + 1) (by positivity)
  refine ⟨2 ^ 16 * 2 ^ (cM + 2), cM, cZ, C, hC, fun T h0 => ?_⟩
  have hn : 1 ≤ T.length := List.length_pos_iff.2 h0
  obtain ⟨P1, P2, P3⟩ := cap3 (cM := cM) hn rfl
  obtain ⟨w1, w2, w3⟩ := hw T.length hn
  set cP := 2 ^ 16 * 2 ^ (cM + 2)
  set P := pP cP T.length
  set J := pJ T.length with hJ
  set M := pM cM T.length
  set Z := cZ * T.length
  set pwl := pW cP cM T.length
  have hP3 : ∀ j < J, 3 ^ j ≤ P := fun j hj => P1 j (by omega)
  have hA := (hs_agr (T := T) (pw := pwl) (M := M) (Z := Z) hP3 J le_rfl).1
  set D := Dt T P pwl M Z with hDd
  have hD : Scaled D := dt_scaled T P pwl M Z
  have hT : Text D T := dt_text T P pwl M Z
  set h := hs T T.length P pwl M Z J
  have hh : pH cP cM cZ T T.length = h := rfl
  -- every `b`
  have each : ∀ b, 2 ≤ b → b ≤ J + 1 → Generates (outB 1300 (2 ^ 14) T T.length P J h b) T ∧
      (((3:ℝ) / 2) ^ b ≤ 9 / 4 * T.length → ∀ u : ℝ, HB T u → 1 ≤ u → (gamma T : ℝ) ≤ 240 * u →
        (size (outB 1300 (2 ^ 14) T T.length P J h b) : ℝ) ≤
          C * (gamma T * ell T.length (gamma T) / b + (((3:ℝ) / 2) ^ b) ^ 10 * u)) := by
    intro b hb hbJ
    obtain ⟨V1, V2⟩ := vB_spec hn hb P1
    set V := vB P J T.length b with hVd
    set K := 3 ^ b / 2 ^ b + 1 with hKd
    have hJ2 : 2 ≤ J := by rw [hJ]; unfold pJ; omega
    have hKB : kB P b = K := kB_spec (P1 b (by omega))
    obtain ⟨K1, K2⟩ := fl_bounds b
    have hB := two_le_B hb
    have hK2 : 2 ≤ K := by
      have : (2:ℝ) ≤ (K:ℝ) := by linarith
      exact_mod_cast this
    let m : ℕ → ℕ := fun v => 3 ^ (b * (v + 2)) / 2 ^ (b * (v + 2)) + 1
    have hm : ∀ v < V, kB P (b * (v + 2)) = m v := by
      intro v hv
      refine kB_spec (P1 _ ?_)
      have h1 := (Nat.mul_le_mul_left b hv).trans V2
      have h2 : b * (v + 2) = b * (v + 1) + b := by ring
      have h3 : b ≤ b * (v + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h4 : b * (v + 1) ≤ J := h1
      omega
    have hsp := spec_lists hD hT hA (by omega) V2 hK2 m
    have hrun := run_sts (P := P) (J := J) hT hsp rfl hKB hK2 hm P3 (hn.trans P3)
    have hout : outB 1300 (2 ^ 14) T T.length P J h b =
        gr (sts K (tblB (2 ^ 14) T T.length h b K) (fun v => cobB T T.length h b (m v) v) V ++
          [(T, best (sts K (tblB (2 ^ 14) T T.length h b K) (fun v => cobB T T.length h b (m v) v) V) T)]) := by
      unfold outB gr; rw [hrun, List.map_append]; rfl
    rw [hout]
    refine ⟨fin_generates (sts_ok hsp (by omega) V le_rfl) h0, fun hbn u hu hu1 hγ => ?_⟩
    rw [gr_size]
    refine hmaster T h0 D hD hT b V K m _ _ hsp hb K1 K2 (fun v => ?_) (fun v => ?_) V1 (fun j hj => ?_) u hu hu1 hγ
    · have := (fl_bounds (b * (v + 2))).1
      refine le_trans (le_of_eq ?_) this
      rw [← pow_add, ← pow_mul]; congr 1; ring
    · have := (fl_bounds (b * (v + 2))).2
      refine this.trans (le_of_eq ?_)
      rw [mul_assoc, ← pow_add, ← pow_mul]; congr 2; ring
    · obtain ⟨L, seqs, hco⟩ := colOrd (T := T) (Z := Z) hP3 (fun r hr => pW_get P2 hr) (show j < J by omega)
      have hjn : ((3:ℝ) / 2) ^ j ≤ T.length := by
        refine le_trans ?_ ((V1 V).2 le_rfl)
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hj.le
      exact colour_step hD hT h0 hco (by
        show _ ≤ 3 / 2 * (T.length : ℝ)
        have : (0:ℝ) ≤ T.length := Nat.cast_nonneg _
        linarith) hser w1 w2 w3
  obtain ⟨g1, g2, g3⟩ := minG_spec ((List.range J).map fun b => outB 1300 (2 ^ 14) T T.length P J h (b + 2))
    (outB 1300 (2 ^ 14) T T.length P J h 2)
  have hprog : prog 1300 (2 ^ 14) cP cM cZ T = minG (outB 1300 (2 ^ 14) T T.length P J h 2)
    ((List.range J).map fun b => outB 1300 (2 ^ 14) T T.length P J h (b + 2)) := rfl
  rw [hprog]
  constructor
  · rcases g1 with g1 | g1
    · rw [g1]; exact (each 2 le_rfl (by rw [hJ]; unfold pJ; omega)).1
    · obtain ⟨b, hb, e⟩ := List.mem_map.1 g1
      rw [← e]; exact (each (b + 2) (by omega) (by have := List.mem_range.1 hb; omega)).1
  · intro b hb hbn u hu hu1 hγ
    have hbJ := pow_J' hn hbn
    refine le_trans ?_ ((each b hb hbJ).2 hbn u hu hu1 hγ)
    have := g3 _ (List.mem_map.2 ⟨b - 2, List.mem_range.2 (by omega), rfl⟩)
    rw [Nat.sub_add_cancel hb] at this
    exact_mod_cast this

end Grammar.Parts
