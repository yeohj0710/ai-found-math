import CyclicFeedback.Subset
import CyclicFeedback.Layered
import CyclicFeedback.PathExchange

/-! The example digraph, its girth and the cycle in it (sections 5 to 7). -/

open Finset
set_option linter.all false
open scoped Classical
namespace CyclicFeedback
/-! ### The example -/
section
variable (d Bn : ℕ)
/-- number of choices of parts -/
def Nw : ℕ := Fintype.card (Fin (2*d) → Fin 16)
/-- number of transitions between layers -/
noncomputable def Jt : ℕ := 2 * ((Box d).card * KK d)
/-- length of a group, of a block -/
noncomputable def Rg : ℕ := Jt d * Nw d * d
noncomputable def Hb : ℕ := DD d 1 * Rg d
/-- length of a window arc -/
noncomputable def qw : ℕ := Bn * DD d 1 * Jt d * Nw d
/-- length of the cycle -/
noncomputable def Gl : ℕ := Bn * Hb d
/-- vertices of the example: the cycle, entry layers, layered network, window arcs, long arcs -/
inductive GV : Type
  | cyc (b : Fin Bn) (m : Fin (DD d 1)) (r : Fin (Rg d))
  | ent (b : Fin Bn) (m : Fin (DD d 1)) (l : Fin (Hb d)) (i : Fin (Hb d))
  | nod (b : Fin Bn) (j : Fin (Jt d + 1)) (x : {x // x ∈ Box d}) (i : Fin (Hb d))
  | win (b : Fin Bn) (j : Fin (Jt d)) (t : {t // t ∈ Tr d}) (l : Fin (qw d Bn)) (i : Fin 8)
  | lon (b : Fin Bn) (j : Fin (Jt d)) (l : Fin (qw d Bn * d)) (i : Fin (8 * DD d 1 * Nw d))
end
variable {d Bn : ℕ}
noncomputable instance : Fintype (GV d Bn) := Fintype.ofEquiv
  ((Fin Bn × Fin (DD d 1) × Fin (Rg d)) ⊕ (Fin Bn × Fin (DD d 1) × Fin (Hb d) × Fin (Hb d)) ⊕ (Fin Bn × Fin (Jt d + 1) × {x // x ∈ Box d} × Fin (Hb d)) ⊕
    (Fin Bn × Fin (Jt d) × {t // t ∈ Tr d} × Fin (qw d Bn) × Fin 8) ⊕ (Fin Bn × Fin (Jt d) × Fin (qw d Bn * d) × Fin (8 * DD d 1 * Nw d)))
  { toFun := fun x => match x with
      | .inl (b, m, r) => .cyc b m r | .inr (.inl (b, m, l, i)) => .ent b m l i | .inr (.inr (.inl (b, j, x, i))) => .nod b j x i
      | .inr (.inr (.inr (.inl (b, j, t, l, i)))) => .win b j t l i | .inr (.inr (.inr (.inr (b, j, l, i)))) => .lon b j l i
    invFun := fun x => match x with
      | .cyc b m r => .inl (b, m, r) | .ent b m l i => .inr (.inl (b, m, l, i)) | .nod b j x i => .inr (.inr (.inl (b, j, x, i)))
      | .win b j t l i => .inr (.inr (.inr (.inl (b, j, t, l, i)))) | .lon b j l i => .inr (.inr (.inr (.inr (b, j, l, i))))
    left_inv := by rintro (⟨b, m, r⟩ | ⟨b, m, l, i⟩ | ⟨b, j, x, i⟩ | ⟨b, j, t, l, i⟩ | ⟨b, j, l, i⟩) <;> rfl
    right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl }
/-- position on the cycle -/
noncomputable def pos (d : ℕ) (b m r : ℕ) : ℕ := b * Hb d + m * Rg d + r
/-- the mark of a group -/
def mrk (d m : ℕ) : ℕ := DD d 1 + 1 + m
/-- arcs of the example -/
def GA (d Bn : ℕ) : GV d Bn → GV d Bn → Prop
  | .cyc b m r, .cyc b' m' r' => (pos d b m r + 1) % Gl d Bn = pos d b' m' r'
  | .cyc b m _, .ent b' m' l _ => b = b' ∧ m = m' ∧ (l:ℕ) = 0
  | .ent b m l _, .ent b' m' l' _ => b = b' ∧ m = m' ∧ (l':ℕ) = l + 1
  | .ent b m l _, .nod b' j x _ => b = b' ∧ (l:ℕ) + 1 = Hb d ∧ (j:ℕ) = 0 ∧ x.1 = fun _ => mrk d m
  | .nod b j x _, .nod b' j' y _ => b = b' ∧ (j':ℕ) = j + 1 ∧ x.1 ≤ y.1
  | .nod b j x _, .win b' j' t l _ => b = b' ∧ (j':ℕ) = j ∧ (l:ℕ) = 0 ∧ x.1 = (pr t.1).1
  | .win b j t l _, .win b' j' t' l' _ => b = b' ∧ j = j' ∧ t = t' ∧ (l':ℕ) = l + 1
  | .win b j t l _, .nod b' j' y _ => b = b' ∧ (j':ℕ) = j + 1 ∧ (l:ℕ) + 1 = qw d Bn ∧ y.1 = (pr t.1).2
  | .nod b j x _, .lon b' j' l _ => b = b' ∧ (j':ℕ) = j ∧ (l:ℕ) = 0 ∧ x.1 = fun _ => KK d
  | .lon b j l _, .lon b' j' l' _ => b = b' ∧ j = j' ∧ (l':ℕ) = l + 1
  | .lon b j l _, .nod b' j' y _ => b = b' ∧ (j':ℕ) = j + 1 ∧ (l:ℕ) + 1 = qw d Bn * d ∧ y.1 = fun _ => 1
  | .nod b j x _, .cyc b' m _ => b = b' ∧ (j:ℕ) = Jt d ∧ x.1 = fun _ => mrk d m - 1
  | _, _ => False
lemma qw_d : qw d Bn * d = Gl d Bn := by unfold qw Gl Hb Rg; ring
lemma pos_lt (b : Fin Bn) (m : Fin (DD d 1)) (r : Fin (Rg d)) : pos d b m r < Gl d Bn := by
  unfold pos Gl
  have h1 : (m:ℕ) * Rg d + r < Hb d := by
    have := Nat.mul_le_mul_right (Rg d) (Nat.succ_le_of_lt m.2); have := r.2
    unfold Hb; rw [Nat.succ_mul] at *; omega
  have := Nat.mul_le_mul_right (Hb d) (Nat.succ_le_of_lt b.2)
  rw [Nat.succ_mul] at this; omega
/-- what a walk of length `r` from a cycle vertex at position `c` tells about its end -/
def Inv (d Bn c r : ℕ) : GV d Bn → Prop
  | .cyc b m ρ => ∃ s, (c + s) % Gl d Bn = pos d b m ρ ∧ s ≤ r ∧ (s = 0 → r = 0)
  | .ent b m l _ => ∃ s, ∃ ρ : Fin (Rg d), (c + s) % Gl d Bn = pos d b m ρ ∧ s + l + 1 ≤ r
  | .nod b _ x _ => ∃ s, ∃ (m : Fin (DD d 1)) (ρ : Fin (Rg d)), (c + s) % Gl d Bn = pos d b m ρ ∧ s + Hb d + 1 ≤ r ∧ ∀ a < mrk d m, s + qw d Bn * cnt a x.1 ≤ r
  | .win b _ t l _ => ∃ s, ∃ (m : Fin (DD d 1)) (ρ : Fin (Rg d)), (c + s) % Gl d Bn = pos d b m ρ ∧ s + Hb d + 1 ≤ r ∧ ∀ a < mrk d m, s + qw d Bn * cnt a (pr t.1).1 + l ≤ r
  | .lon b _ l _ => ∃ s, ∃ (m : Fin (DD d 1)) (ρ : Fin (Rg d)), (c + s) % Gl d Bn = pos d b m ρ ∧ s + Hb d + 1 ≤ r ∧ s + l ≤ r
lemma cnt_le (a : ℕ) (x : Fin d → ℕ) : cnt a x ≤ d := by
  unfold cnt; refine (sum_le_card_nsmul _ _ 1 fun j _ => by split_ifs <;> omega).trans ?_; simp
lemma cnt_const {a b : ℕ} : cnt (d := d) a (fun _ => b) = if b ≤ a then d else 0 := by unfold cnt; split_ifs <;> simp
lemma mrk_mem (m : Fin (DD d 1)) : mrk d m ∈ MM d := mem_MM.2 (by have := m.2; unfold mrk; omega)
theorem inv_walk (hd : 0 < d) {b0 : Fin Bn} {m0 : Fin (DD d 1)} {ρ0 : Fin (Rg d)} {x : GV d Bn} {r : ℕ} (hw : Step (GA d Bn) (.cyc b0 m0 ρ0) x r) :
    Gl d Bn ≤ r ∨ Inv d Bn (pos d b0 m0 ρ0) r x := by
  induction hw with
  | nil => exact Or.inr ⟨0, by rw [add_zero]; exact Nat.mod_eq_of_lt (pos_lt _ _ _), le_rfl, fun _ => rfl⟩
  | @step w x r _ he ih =>
    rcases ih with ih | ih
    · left; omega
    by_cases hG : Gl d Bn ≤ r + 1
    · exact Or.inl hG
    right
    have hD := DD_pos (d := d) 1
    rcases w with ⟨b, m, ρ⟩ | ⟨b, m, l, i⟩ | ⟨b, j, y, i⟩ | ⟨b, j, t, l, i⟩ | ⟨b, j, l, i⟩ <;>
      rcases x with ⟨b', m', ρ'⟩ | ⟨b', m', l', i'⟩ | ⟨b', j', y', i'⟩ | ⟨b', j', t', l', i'⟩ | ⟨b', j', l', i'⟩ <;> simp only [GA] at he
    · obtain ⟨s, h1, h2, h3⟩ := ih
      refine ⟨s+1, ?_, by omega, by omega⟩
      rw [← he, ← h1, ← add_assoc, Nat.mod_add_mod]
    · obtain ⟨rfl, rfl, h0⟩ := he
      obtain ⟨s, h1, h2, h3⟩ := ih
      exact ⟨s, ρ, h1, by omega⟩
    · obtain ⟨rfl, rfl, h0⟩ := he
      obtain ⟨s, ρ, h1, h2⟩ := ih
      exact ⟨s, ρ, h1, by omega⟩
    · obtain ⟨rfl, h0, _, h3⟩ := he
      obtain ⟨s, ρ, h1, h2⟩ := ih
      refine ⟨s, m, ρ, h1, by omega, fun a ha => ?_⟩
      rw [h3, cnt_const, if_neg (by omega)]; omega
    · -- leaving the network
      obtain ⟨rfl, _, h3⟩ := he
      obtain ⟨s, m, ρ, h1, h2, h4⟩ := ih
      have hm' : mrk d m' - 1 = DD d 1 + m' := by unfold mrk; omega
      by_cases hc : (m':ℕ) ≤ m
      · exfalso
        have := h4 (mrk d m' - 1) (by rw [hm']; unfold mrk; omega)
        rw [h3, cnt_const, if_pos le_rfl, qw_d] at this; omega
      · -- a jump forward
        have R1 := ρ.2; have R2 := ρ'.2
        have e1 : (m':ℕ) * Rg d = m * Rg d + (m' - m) * Rg d := by rw [← Nat.add_mul]; congr 1; omega
        have e2 : 1 * Rg d ≤ (m' - m) * Rg d := Nat.mul_le_mul_right _ (by omega)
        have e3 : pos d b m' ρ' = pos d b m ρ + ((m' - m) * Rg d + ρ' - ρ) := by unfold pos; omega
        have e4 : ((m':ℕ) - m) * Rg d + ρ' - ρ ≤ Hb d := by
          have h5 : (m':ℕ) * Rg d + Rg d ≤ Hb d := by
            have := Nat.mul_le_mul_right (Rg d) (Nat.succ_le_of_lt m'.2); rw [Nat.succ_mul] at this; exact this
          omega
        refine ⟨s + ((m' - m) * Rg d + ρ' - ρ), ?_, by omega, by omega⟩
        rw [← add_assoc, Nat.add_mod, h1, Nat.add_mod_mod, ← e3]
        exact Nat.mod_eq_of_lt (pos_lt _ _ _)
    · obtain ⟨rfl, _, h3⟩ := he
      obtain ⟨s, m, ρ, h1, h2, h4⟩ := ih
      refine ⟨s, m, ρ, h1, by omega, fun a ha => ?_⟩
      have := h4 a ha
      have := Nat.mul_le_mul_left (qw d Bn) (cnt_anti a h3); omega
    · obtain ⟨rfl, _, h0, h3⟩ := he
      obtain ⟨s, m, ρ, h1, h2, h4⟩ := ih
      refine ⟨s, m, ρ, h1, by omega, fun a ha => ?_⟩
      have := h4 a ha; rw [h3] at this; omega
    · obtain ⟨rfl, _, h0, h3⟩ := he
      obtain ⟨s, m, ρ, h1, h2, h4⟩ := ih
      exact ⟨s, m, ρ, h1, by omega, by omega⟩
    · obtain ⟨rfl, _, h0, h3⟩ := he
      obtain ⟨s, m, ρ, h1, h2, h4⟩ := ih
      refine ⟨s, m, ρ, h1, by omega, fun a ha => ?_⟩
      have := h4 a ha
      have := Nat.mul_le_mul_left (qw d Bn) (cnt_pr a t.1)
      rw [h3]; rw [mul_add, mul_one] at this; omega
    · obtain ⟨rfl, _, rfl, h0⟩ := he
      obtain ⟨s, m, ρ, h1, h2, h4⟩ := ih
      refine ⟨s, m, ρ, h1, by omega, fun a ha => ?_⟩
      have := h4 a ha; omega
    · obtain ⟨rfl, _, h0, h3⟩ := he
      obtain ⟨s, m, ρ, h1, h2, h4⟩ := ih
      exfalso; have := qw_d (d := d) (Bn := Bn); omega
    · obtain ⟨rfl, _, h0⟩ := he
      obtain ⟨s, m, ρ, h1, h2, h4⟩ := ih
      exact ⟨s, m, ρ, h1, by omega, by omega⟩
/-- rank outside the cycle -/
noncomputable def rk : GV d Bn → ℕ
  | .cyc _ _ _ => 0
  | .ent _ _ l _ => l
  | .nod _ j _ _ => Hb d + j * (qw d Bn * d + 2)
  | .win _ j _ l _ => Hb d + j * (qw d Bn * d + 2) + 1 + l
  | .lon _ j l _ => Hb d + j * (qw d Bn * d + 2) + 1 + l
def isCyc : GV d Bn → Prop
  | .cyc _ _ _ => True
  | _ => False
lemma rk_lt (hd : 0 < d) {x y : GV d Bn} (h : GA d Bn x y) (hx : ¬ isCyc x) (hy : ¬ isCyc y) : rk x < rk y := by
  have hq : qw d Bn ≤ qw d Bn * d := Nat.le_mul_of_pos_right _ hd
  have e : ∀ j, (j+1) * (qw d Bn * d + 2) = j * (qw d Bn * d + 2) + (qw d Bn * d + 2) := fun j => by ring
  rcases x with ⟨b, m, ρ⟩ | ⟨b, m, l, i⟩ | ⟨b, j, x, i⟩ | ⟨b, j, t, l, i⟩ | ⟨b, j, l, i⟩ <;>
    rcases y with ⟨b', m', ρ'⟩ | ⟨b', m', l', i'⟩ | ⟨b', j', y', i'⟩ | ⟨b', j', t', l', i'⟩ | ⟨b', j', l', i'⟩ <;> simp only [GA] at h <;> simp only [isCyc, not_true] at hx hy <;> simp only [rk]
  · omega
  · have := l.2; omega
  · rw [h.2.1, e]; omega
  · rw [h.2.1]; omega
  · rw [h.2.1]; omega
  · rw [h.2.1, e]; have := l.2; omega
  · rw [h.2.1]; omega
  · rw [h.2.1, e]; have := l.2; omega
  · rw [h.2.1]; omega
theorem girth_L (hd : 0 < d) : GirthGe (GA d Bn) (Gl d Bn) := by
  intro v r hw hr
  -- a closed walk meets the cycle
  have dich : ∀ w r, Step (GA d Bn) v w r → 0 < r → (¬ isCyc w ∧ rk v < rk w) ∨ ∃ (b : Fin Bn) (m : Fin (DD d 1)) (ρ : Fin (Rg d)) (r1 r2 : ℕ), Step (GA d Bn) v (.cyc b m ρ) r1 ∧ Step (GA d Bn) (.cyc b m ρ) w r2 ∧ r1 + r2 = r := by
    intro w r hw
    induction hw with
    | nil => intro h; omega
    | @step w x r hw he ih =>
      intro _
      by_cases hx : isCyc x
      · rcases x with ⟨b, m, ρ⟩ | _ | _ | _ | _
        · exact Or.inr ⟨b, m, ρ, r+1, 0, hw.step he, Step.nil, rfl⟩
        all_goals exact absurd hx (by simp [isCyc])
      by_cases h0 : r = 0
      · subst h0; cases hw
        by_cases hv : isCyc v
        · rcases v with ⟨b, m, ρ⟩ | _ | _ | _ | _
          · exact Or.inr ⟨b, m, ρ, 0, 1, Step.nil, Step.nil.step he, rfl⟩
          all_goals exact absurd hv (by simp [isCyc])
        · exact Or.inl ⟨hx, rk_lt hd he hv hx⟩
      rcases ih (by omega) with ⟨h1, h2⟩ | ⟨b, m, ρ, r1, r2, h1, h2, h3⟩
      · exact Or.inl ⟨hx, h2.trans (rk_lt hd he h1 hx)⟩
      · exact Or.inr ⟨b, m, ρ, r1, r2+1, h1, h2.step he, by omega⟩
  rcases dich v r hw hr with ⟨_, h1⟩ | ⟨b, m, ρ, r1, r2, h1, h2, h3⟩
  · exact absurd h1 (lt_irrefl _)
  have cl := h2.append h1
  rcases inv_walk hd cl with h4 | ⟨s, h4, h5, h6⟩
  · omega
  by_contra hc
  have p := pos_lt b m ρ
  have s0 : s = 0 := by
    by_contra hs
    rcases lt_or_ge (pos d b m ρ + s) (Gl d Bn) with h7 | h7
    · rw [Nat.mod_eq_of_lt h7] at h4; omega
    · rw [Nat.mod_eq_sub_mod h7, Nat.mod_eq_of_lt (by omega)] at h4; omega
  have := h6 s0; omega
/-- the vertices of the cycle -/
noncomputable def SC (d Bn : ℕ) : Finset (GV d Bn) := univ.filter isCyc
lemma mem_SC {x : GV d Bn} : x ∈ SC d Bn ↔ isCyc x := by unfold SC; rw [mem_filter]; simp
theorem fvs_L (hd : 0 < d) : FVS (GA d Bn) (SC d Bn) := by
  have key : ∀ v w, Relation.TransGen (On (GA d Bn) (SC d Bn)ᶜ) v w → rk v < rk w := by
    intro v w h
    have one : ∀ v w, On (GA d Bn) (SC d Bn)ᶜ v w → rk v < rk w := by
      intro v w h; obtain ⟨h1, h2, h3⟩ := h
      rw [mem_compl, mem_SC] at h1 h2; exact rk_lt hd h3 h1 h2
    induction h with
    | single h => exact one _ _ h
    | tail _ h ih => exact ih.trans (one _ _ h)
  intro v h; exact lt_irrefl _ (key v v h)
lemma Rg_pos (hd : 0 < d) : 0 < Rg d := by
  unfold Rg Jt Nw
  have h1 : 0 < (Box d).card := card_pos.2 ⟨_, cl_mem (fun _ => 1)⟩
  have h2 := KK_pos (d := d)
  have h3 : 0 < Fintype.card (Fin (2*d) → Fin 16) := Fintype.card_pos
  positivity
lemma Hb_pos (hd : 0 < d) : 0 < Hb d := Nat.mul_pos (DD_pos _) (Rg_pos hd)
lemma exists_pos (hd : 0 < d) {n : ℕ} (hn : n < Gl d Bn) : ∃ (b : Fin Bn) (m : Fin (DD d 1)) (r : Fin (Rg d)), pos d b m r = n := by
  have h1 := Hb_pos hd; have h2 := Rg_pos hd
  refine ⟨⟨n / Hb d, (Nat.div_lt_iff_lt_mul h1).2 hn⟩, ⟨n % Hb d / Rg d, (Nat.div_lt_iff_lt_mul h2).2 (Nat.mod_lt _ h1)⟩, ⟨n % Hb d % Rg d, Nat.mod_lt _ h2⟩, ?_⟩
  unfold pos; simp only
  have e1 := Nat.div_add_mod' n (Hb d); have e2 := Nat.div_add_mod' (n % Hb d) (Rg d)
  omega
theorem cyc_L (hd : 0 < d) (hB : 0 < Bn) : ¬ Acyc (GA d Bn) (SC d Bn) := by
  intro ha
  have hG : 0 < Gl d Bn := Nat.mul_pos hB (Hb_pos hd)
  obtain ⟨b0, m0, r0, h0⟩ := exists_pos hd hG
  have key : ∀ n, n < Gl d Bn → ∀ b m r, pos d (b : Fin Bn) (m : Fin (DD d 1)) (r : Fin (Rg d)) = n → Relation.ReflTransGen (On (GA d Bn) (SC d Bn)) (.cyc b0 m0 r0) (.cyc b m r) ∨ n = 0 := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _; exact Or.inr rfl
    | succ n ih =>
      intro hn b m r h
      left
      obtain ⟨b', m', r', h'⟩ := exists_pos hd (show n < Gl d Bn by omega)
      have ar : On (GA d Bn) (SC d Bn) (.cyc b' m' r') (.cyc b m r) :=
        ⟨mem_SC.2 trivial, mem_SC.2 trivial, by simp only [GA]; rw [h', h]; exact Nat.mod_eq_of_lt hn⟩
      rcases ih (by omega) b' m' r' h' with h1 | h1
      · exact h1.tail ar
      · refine Relation.ReflTransGen.single ⟨mem_SC.2 trivial, mem_SC.2 trivial, ?_⟩
        simp only [GA]; rw [h0, h, h1]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨b, m, r, h⟩ := exists_pos hd (show Gl d Bn - 1 < Gl d Bn by omega)
  have last : On (GA d Bn) (SC d Bn) (.cyc b m r) (.cyc b0 m0 r0) :=
    ⟨mem_SC.2 trivial, mem_SC.2 trivial, by simp only [GA]; rw [h, h0, Nat.sub_add_cancel hG]; exact Nat.mod_self _⟩
  rcases key _ (by omega) b m r h with h1 | h1
  · exact ha _ (Relation.TransGen.tail' h1 last)
  · -- a cycle of length one
    refine ha (.cyc b0 m0 r0) (Relation.TransGen.single ⟨mem_SC.2 trivial, mem_SC.2 trivial, ?_⟩)
    simp only [GA]; rw [h0, show Gl d Bn = 1 by omega]
end CyclicFeedback
