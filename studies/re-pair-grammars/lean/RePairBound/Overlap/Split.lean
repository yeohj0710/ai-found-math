import RePairBound.Overlap.Blocks

/-! Lemma 5 of paper 4: a step removes a cut in one copy of a word and keeps it in another. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP.Ov
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
lemma ux_refl {S : Set ℤ} {a : ℤ} (h : a ∈ S) (Y : List α) : UX w S Y a a := ⟨h, h, le_rfl, fun c d hcd c1 c2 => by have := hcd.2.2.1; omega⟩
/-- one more token on the left -/
lemma ux_cons {S : Set ℤ} {Y : List α} {a b c : ℤ} (h : Adj S a b) (e : wd w a b = Y) (hU : UX w S Y b c) : UX w S Y a c := by
  refine ⟨h.1, hU.2.1, h.2.2.1.le.trans hU.2.2.1, fun p q hpq h1 h2 => ?_⟩
  rcases h.2.2.2 p hpq.1 with h3 | h3
  · obtain rfl : p = a := le_antisymm h3 h1
    rw [hpq.right h]; exact e
  · exact hU.2.2.2 p q hpq h3 h2
variable (H) in
/-- step `t` doubles the token at `a`, and the block from `a` to `b` was uniform before -/
def Dbl (t : ℕ) (a b : ℤ) : Prop := a ∈ H.C (t+1) ∧ b ∈ H.C (t+1) ∧ a < b ∧ (∃ Y, UX w (H.C t) Y a b) ∧ ∃ l, Adj (H.C t) a (a+l) ∧ Adj (H.C t) (a+l) (a+2*l) ∧ a+l ∉ H.C (t+1)
/-- **Lemma 5.** Step `t` removes a cut in one copy and keeps it in another: the run on the left reaches the end of the block and doubles its first token, or a cut on the left is missed. -/
theorem split {s t : ℕ} (hst : s ≤ t) (ht : t < R) {a a' l y : ℤ} (raw : Same w a a' l) (ag : Ag (H.C s) (H.C s) a a' l) (a0 : a ∈ H.C (t+1)) (al : a+l ∈ H.C s) (y0 : 0 < y) (yl : y < l)
    (h1 : a+y ∈ H.C (t+1)) (h2 : a'+y ∈ H.C t \ H.C (t+1)) :
    Dbl H t a (a+y) ∨ ∃ c, 0 < c ∧ c ≤ y ∧ (a+c ∈ Mi H s t ∨ a'+c ∈ Mi H s t) ∧ ∃ Y, UX w (H.C t) Y (a'+c) (a'+y) ∧ UX w (H.C t) Y (a+c) (a+y) := by
  have m1 := H.anti (Nat.le_succ t) (by omega : t+1 ≤ R)
  have ms := H.anti hst ht.le
  have as : a ∈ H.C s := ms (m1 a0)
  have a's : a' ∈ H.C s := by have := (ag 0 le_rfl (by omega)).1 (by rwa [add_zero]); rwa [add_zero] at this
  have a'l : a'+l ∈ H.C s := mem_coe.1 ((ag l (by omega) le_rfl).1 al)
  have ty : ∀ c, 0 < c → c < l → ∀ u v, Site w (H.C s) u v (a+c) ↔ Site w (H.C s) u v (a'+c) := fun c c0 cl u v =>
    ⟨site_tr raw ag le_rfl c0 cl le_rfl (by rwa [add_zero]) al, site_tr raw.symm ag.symm le_rfl c0 cl le_rfl (by rwa [add_zero]) a'l⟩
  have mi1 : ∀ c, 0 < c → c < l → a+c ∈ H.C t → Site w (H.C t) (H.x t) (H.y t) (a'+c) → ¬ Site w (H.C t) (H.x t) (H.y t) (a+c) → a+c ∈ Mi H s t := by
    intro c c0 cl h3 h4 h5
    obtain ⟨u, v, h6⟩ := H.site_ex hst ht.le h4
    exact mem_filter.2 ⟨h3, h5, a'+c, u, v, h4, h6, (ty c c0 cl u v).2 h6⟩
  have mi2 : ∀ c, 0 < c → c < l → a'+c ∈ H.C t → Site w (H.C t) (H.x t) (H.y t) (a+c) → ¬ Site w (H.C t) (H.x t) (H.y t) (a'+c) → a'+c ∈ Mi H s t := by
    intro c c0 cl h3 h4 h5
    obtain ⟨u, v, h6⟩ := H.site_ex hst ht.le h4
    exact mem_filter.2 ⟨h3, h5, a+c, u, v, h4, h6, (ty c c0 cl u v).1 h6⟩
  have st := H.st t ht
  obtain ⟨h2a, h2b⟩ := mem_sdiff.1 h2
  have S' := ((st.2 _ (mem_coe.2 h2a)).1 (fun h => h2b (mem_coe.1 h))).1
  by_cases S1 : Site w (H.C t) (H.x t) (H.y t) (a+y)
  swap
  · exact Or.inr ⟨y, y0, le_rfl, Or.inl (mi1 y y0 yl (m1 h1) S' S1), [], ux_refl (mem_coe.2 h2a) _, ux_refl (mem_coe.2 (m1 h1)) _⟩
  -- the pair is a square
  have hxy : H.y t = H.x t := by
    by_contra hne
    refine ((st.2 _ (mem_coe.2 (m1 h1))).2 ⟨S1, fun g hg => ?_⟩) (mem_coe.2 h1)
    by_contra hh
    obtain ⟨g1, g2, k1, k2, k3, k4⟩ := ((st.2 g hg.1).1 hh).1
    obtain ⟨g3, g4, i1, i2, i3, i4⟩ := S1
    rw [k2.right hg] at k4; rw [i1.left hg] at i3; exact hne (k4.symm.trans i3)
  -- a cut with this pair is removed when the cut before it stays
  have rem : ∀ b g, Site w (H.C t) (H.x t) (H.y t) b → Adj (H.C t) g b → (b ∉ H.C (t+1) ↔ g ∈ H.C (t+1)) := by
    intro b g hb hg
    rw [← mem_coe, ← mem_coe (a := g), st.2 b hg.2.1]
    exact ⟨fun h => h.2 g hg, fun h => ⟨hb, fun g' hg' => by rwa [hg'.left hg]⟩⟩
  have key : ∀ (k : ℕ) (c : ℤ), c.toNat = k → 0 < c → c ≤ y → Site w (H.C t) (H.x t) (H.y t) (a+c) → Site w (H.C t) (H.x t) (H.y t) (a'+c) → (a+c ∈ H.C (t+1) ↔ a'+c ∉ H.C (t+1)) →
      UX w (H.C t) (H.x t) (a+c) (a+y) → UX w (H.C t) (H.x t) (a'+c) (a'+y) →
      Dbl H t a (a+y) ∨ ∃ c, 0 < c ∧ c ≤ y ∧ (a+c ∈ Mi H s t ∨ a'+c ∈ Mi H s t) ∧ ∃ Y, UX w (H.C t) Y (a'+c) (a'+y) ∧ UX w (H.C t) Y (a+c) (a+y) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro c ck c0 cy s1 s2 dif U1 U2
      obtain ⟨g, e, i1, i2, i3, i4⟩ := id s1
      obtain ⟨g', e', j1, j2, j3, j4⟩ := id s2
      obtain ⟨q1, q2⟩ := wd_sub i1 j1 (i3.trans j3.symm)
      obtain ⟨q3, q4⟩ := wd_sub i1 i2 (i3.trans (i4.trans hxy).symm)
      have g0 : a ≤ g := by rcases i1.2.2.2 a (mem_coe.2 (m1 a0)) with h | h <;> omega
      have lt := i1.2.2.1
      obtain ⟨c', hc'⟩ : ∃ c', c' = g - a := ⟨_, rfl⟩
      obtain rfl : g = a + c' := by omega
      obtain rfl : g' = a' + c' := by omega
      have d' : a+c' ∈ H.C (t+1) ↔ a'+c' ∉ H.C (t+1) := by
        have r1 := rem _ _ s1 i1; have r2 := rem _ _ s2 j1; tauto
      have V1 := ux_cons i1 i3 U1; have V2 := ux_cons j1 j3 U2
      rcases (show 0 ≤ c' by omega).eq_or_lt with h0 | h0
      · subst h0
        rw [add_zero] at i1 V1 q3
        refine Or.inl ⟨a0, h1, by omega, ⟨_, V1⟩, c, i1, ?_, ?_⟩
        · rwa [show a+2*c = e by omega]
        · exact (rem _ _ s1 i1).2 a0
      · by_cases p1 : Site w (H.C t) (H.x t) (H.y t) (a+c')
        · by_cases p2 : Site w (H.C t) (H.x t) (H.y t) (a'+c')
          · exact ih c'.toNat (by omega) c' rfl h0 (by omega) p1 p2 d' V1 V2
          · exact Or.inr ⟨c', h0, by omega, Or.inr (mi2 c' h0 (by omega) (mem_coe.1 j1.1) p1 p2), _, V2, V1⟩
        · by_cases p2 : Site w (H.C t) (H.x t) (H.y t) (a'+c')
          · exact Or.inr ⟨c', h0, by omega, Or.inl (mi1 c' h0 (by omega) (mem_coe.1 i1.1) p2 p1), _, V2, V1⟩
          · exfalso
            have k1 : a+c' ∈ H.C (t+1) := by by_contra hh; exact p1 ((st.2 _ i1.1).1 hh).1
            have k2 : a'+c' ∈ H.C (t+1) := by by_contra hh; exact p2 ((st.2 _ j1.1).1 hh).1
            exact d'.1 k1 k2
  exact key _ y rfl y0 le_rfl S1 S' ⟨fun _ => h2b, fun _ => h1⟩ (ux_refl (mem_coe.2 (m1 h1)) _) (ux_refl (mem_coe.2 h2a) _)
end RP.Ov
