import OnlineBinPacking.Defs

/-! The adaptive stage (section 4 of the paper). -/

open Finset
set_option linter.all false
namespace OnlineBinPacking
variable {A : Alg}
/-- how wide the interval for `γ` must be for `M` items -/
def ratio : ℕ → ℝ
  | 0 => 2
  | M+1 => 25 * ratio M * ratio M
lemma ratio_pos : ∀ M, 2 ≤ ratio M
  | 0 => le_rfl
  | M+1 => by have := ratio_pos M; unfold ratio; nlinarith
/-- **The adaptive stage.** After the history `P` the adversary sends `M` items slightly larger than `(1+τ)/7`; with hindsight
all items that opened a bin are larger than the others by a margin `γ`. -/
theorem adapt {τ : ℝ} (hτ : 0 < τ) : ∀ (M : ℕ) (P : List ℝ) (lo hi : ℝ), 0 < lo → ratio M * lo ≤ hi → hi ≤ τ/5 →
    ∃ (l : List ℝ) (γ : ℝ) (O N : Multiset ℝ), l.length = M ∧ lo ≤ γ ∧ γ ≤ hi ∧ (l : Multiset ℝ) = O + N ∧
      O.card = (used (place A P l) \ used (run A P)).card ∧ (∀ a ∈ N, a ≤ (1 + τ + γ/5)/7) ∧ (∀ a ∈ l, (1+τ)/7 ≤ a ∧ a ≤ (1+2*τ)/7) ∧
      ∀ b ∈ used (place A P l) \ used (run A P), ((1+τ) * cnt b (place A P l) + 5*γ)/7 ≤ load b (place A P l)
  | 0, P, lo, hi, h0, h1, h2 => by
    refine ⟨[], lo, 0, 0, rfl, le_rfl, ?_, by simp, by simp [place, used], by simp, by simp, by simp [place, used]⟩
    unfold ratio at h1; linarith
  | M+1, P, lo, hi, h0, h1, h2 => by
    have hr := ratio_pos M
    obtain ⟨v, hv⟩ : ∃ v, v = 5 * ratio M * lo := ⟨_, rfl⟩
    have hv0 : 0 < v := by rw [hv]; positivity
    have e : ratio (M+1) * lo = ratio M * (5*v) := by rw [hv, show ratio (M+1) = 25 * ratio M * ratio M from rfl]; ring
    rw [e] at h1
    have h5v : 5*v ≤ hi := by nlinarith
    obtain ⟨x, hx⟩ : ∃ x, x = (1+τ+v)/7 := ⟨_, rfl⟩
    have hx1 : (1+τ)/7 ≤ x := by rw [hx]; linarith
    have hx2 : x ≤ (1+2*τ)/7 := by rw [hx]; linarith
    obtain ⟨b0, hb0⟩ : ∃ b, b = A (P ++ [x]) := ⟨_, rfl⟩
    have run' : run A (P ++ [x]) = run A P ++ [(b0, x)] := by rw [run_append, hb0]; rfl
    have ur : used (run A (P ++ [x])) = insert b0 (used (run A P)) := by
      rw [run', used_append]; ext b; simp [used]
    have pc : ∀ l, place A P (x :: l) = (b0, x) :: place A (P ++ [x]) l := by intro l; rw [hb0]; rfl
    by_cases hb : b0 ∈ used (run A P)
    · -- the item goes into an old bin: `γ` is chosen above `v`
      obtain ⟨l, γ, O, N, a1, a2, a3, a4, a5, a6, a7, a8⟩ := adapt hτ M (P ++ [x]) (5*v) hi (by linarith) h1 h2
      have hS : used (place A P (x :: l)) \ used (run A P) = used (place A (P ++ [x]) l) \ used (run A (P ++ [x])) := by
        rw [pc, used_cons, ur]; ext b; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact absurd (h ▸ hb) h'
          · exact ⟨h, fun h3 => h3.elim (fun h4 => h' (h4 ▸ hb)) h'⟩
        · rintro ⟨h, h'⟩; exact ⟨Or.inr h, fun h3 => h' (Or.inr h3)⟩
      refine ⟨x :: l, γ, O, x ::ₘ N, by simp [a1], ?_, a3, ?_, ?_, ?_, ?_, ?_⟩
      · have : lo ≤ v := by rw [hv]; nlinarith
        linarith
      · rw [← Multiset.cons_coe, a4, Multiset.add_cons]
      · rw [hS]; exact a5
      · intro a ha
        rcases Multiset.mem_cons.1 ha with h | h
        · rw [h, hx]; linarith
        · exact a6 a h
      · intro a ha
        rcases List.mem_cons.1 ha with h | h
        · rw [h]; exact ⟨hx1, hx2⟩
        · exact a7 a h
      · rw [hS]; intro b h
        have hne : b0 ≠ b := by
          rintro rfl
          rw [ur] at h; simp at h
        rw [pc]; simp only [cnt, load, hne, if_false, zero_add]; exact a8 b h
    · -- the item opens a bin: `γ` is chosen below `v`
      obtain ⟨l, γ, O, N, a1, a2, a3, a4, a5, a6, a7, a8⟩ := adapt hτ M (P ++ [x]) lo (v/5) h0 (by rw [hv]; linarith) (by linarith)
      have hS : used (place A P (x :: l)) \ used (run A P) = insert b0 (used (place A (P ++ [x]) l) \ used (run A (P ++ [x]))) := by
        rw [pc, used_cons, ur]; ext b; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact Or.inl h
          · by_cases h3 : b = b0
            · exact Or.inl h3
            · exact Or.inr ⟨h, fun h4 => h4.elim h3 h'⟩
        · rintro (h | ⟨h, h'⟩)
          · exact ⟨Or.inl h, h ▸ hb⟩
          · exact ⟨Or.inr h, fun h3 => h' (Or.inr h3)⟩
      have hn : b0 ∉ used (place A (P ++ [x]) l) \ used (run A (P ++ [x])) := by rw [ur]; simp
      refine ⟨x :: l, γ, x ::ₘ O, N, by simp [a1], a2, by linarith, ?_, ?_, a6, ?_, ?_⟩
      · rw [← Multiset.cons_coe, a4, Multiset.cons_add]
      · rw [hS, card_insert_of_notMem hn, Multiset.card_cons, a5]
      · intro a ha
        rcases List.mem_cons.1 ha with h | h
        · rw [h]; exact ⟨hx1, hx2⟩
        · exact a7 a h
      · rw [hS]; intro b h
        rcases mem_insert.1 h with h | h
        · rw [pc, h]
          have := load_place (A := A) (b := b0) (P := P ++ [x]) (S := l) fun y hy => (a7 y hy).1
          simp only [cnt, load, if_true]; push_cast
          linarith
        · have hne : b0 ≠ b := by rintro rfl; exact hn h
          rw [pc]; simp only [cnt, load, hne, if_false, zero_add]; exact a8 b h
end OnlineBinPacking
