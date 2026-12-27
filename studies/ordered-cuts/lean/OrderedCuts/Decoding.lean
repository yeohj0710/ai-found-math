import OrderedCuts.PrefixCodes

/-! Decoding and Lemma 5. -/

open Finset
set_option linter.all false
open scoped Classical
namespace OrderedCuts
/-- an output between the extremes of the input multiset -/
def Btw (S : Multiset ℕ) (y : ℕ) : Prop := ∃ a ∈ S, ∃ b ∈ S, a ≤ y ∧ y ≤ b
section
variable {n q : ℕ}
lemma mt_enc {g : Fin n → Fin q} {S : Multiset ℕ} (hS : ∀ a ∈ S, a < n) {m y : ℕ} (hm : ∀ a ∈ S, m ≤ a) (h : Btw (enc g S) y) : Mt g y m := by
  have h1 : ∀ e ∈ enc g S, lo g m ≤ e ∧ e ≤ hi g m := by
    intro e he
    unfold enc at he; rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at he
    rcases he with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact mt_iff.1 (mt_down (hm a ha) (hS a ha) (mt_lo a))
    · exact mt_iff.1 (mt_down (hm a ha) (hS a ha) (mt_hi a))
  obtain ⟨a, ha, b, hb, h2, h3⟩ := h
  exact mt_iff.2 ⟨(h1 a ha).1.trans h2, h3.trans (h1 b hb).2⟩
/-- decoding: the last position through which `y` agrees with the code -/
noncomputable def dec (g : Fin n → Fin q) (y : ℕ) : ℕ := Nat.findGreatest (fun p => Mt g y p) (n-1)
/-- the selector one level down -/
noncomputable def down (F : Multiset ℕ → ℕ) (g : Fin n → Fin q) (S : Multiset ℕ) : ℕ :=
  if Btw S (dec g (F (enc g S))) then dec g (F (enc g S)) else if h : ∃ a, a ∈ S then h.choose else 0
lemma btw_down (F : Multiset ℕ → ℕ) (g : Fin n → Fin q) {S : Multiset ℕ} (hS : S ≠ 0) : Btw S (down F g S) := by
  unfold down
  split_ifs with h1 h2
  · exact h1
  · exact ⟨_, h2.choose_spec, _, h2.choose_spec, le_rfl, le_rfl⟩
  · exact absurd (Multiset.exists_mem_of_ne_zero hS) h2
/-- a decoding error means one extra agreement -/
lemma err_mt {F : Multiset ℕ → ℕ} {g : Fin n → Fin q} {S : Multiset ℕ} (h0 : S ≠ 0) (hS : ∀ a ∈ S, a < n) (hF : Btw (enc g S) (F (enc g S)))
    {b : ℕ} (hb : ∀ a ∈ S, a ≤ b) (hbS : b ∈ S) (he : ¬ Btw S (dec g (F (enc g S)))) : b + 1 < n ∧ Mt g (F (enc g S)) (b+1) := by
  obtain ⟨a0, ha0⟩ := Multiset.exists_mem_of_ne_zero h0
  have ex : ∃ m, m ∈ S := ⟨a0, ha0⟩
  have m1 := Nat.find_spec ex
  have m2 : ∀ a ∈ S, Nat.find ex ≤ a := fun a ha => Nat.find_min' ex ha
  have k1 := mt_enc hS m2 hF
  have k2 : Nat.find ex ≤ dec g (F (enc g S)) := Nat.le_findGreatest (by have := hS _ m1; omega) k1
  have k3 : b < dec g (F (enc g S)) := by
    by_contra hc
    exact he ⟨_, m1, b, hbS, k2, not_lt.1 hc⟩
  have k4 : dec g (F (enc g S)) ≤ n - 1 := Nat.findGreatest_le _
  have k5 : Mt g (F (enc g S)) (dec g (F (enc g S))) := Nat.findGreatest_spec (P := fun p => Mt g (F (enc g S)) p) (by have := hS _ m1; omega) k1
  exact ⟨by omega, mt_down k3 (by omega) k5⟩
lemma pv_update (g : Fin n → Fin q) (i : Fin n) (c : Fin q) : ∀ m : ℕ, m ≤ (i:ℕ) → pv (Function.update g i c) m = pv g m
  | 0, _ => rfl
  | m+1, hm => by
    simp only [pv]; rw [pv_update g i c m (by omega)]
    congr 1
    split_ifs with h
    · rw [Function.update_of_ne]; intro h'; rw [← h'] at hm; simp at hm
    · rfl
lemma sum_update' (i : Fin n) (f : (Fin n → Fin q) → ℕ) : ∑ g, ∑ c, f (Function.update g i c) = q * ∑ g, f g := by
  have h1 : ∑ g, ∑ c, f (Function.update g i c) = ∑ p : (Fin n → Fin q) × Fin q, f (Function.update p.1 i p.2) := by rw [Fintype.sum_prod_type]
  have h2 : ∑ p : (Fin n → Fin q) × Fin q, f (Function.update p.1 i p.2) = ∑ p : (Fin n → Fin q) × Fin q, f p.1 := by
    let e : (Fin n → Fin q) × Fin q ≃ (Fin n → Fin q) × Fin q :=
      { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
        invFun := fun p => (Function.update p.1 i p.2, p.1 i)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact Fintype.sum_equiv e _ _ fun p => rfl
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; rw [mul_sum]
/-- **Decoding errors are rare.** -/
lemma err_count {F : Multiset ℕ → ℕ} {S : Multiset ℕ} (h0 : S ≠ 0) (hS : ∀ a ∈ S, a < n) (hF : ∀ T, T ≠ 0 → Btw T (F T)) :
    q * ∑ g : Fin n → Fin q, (if Btw S (dec g (F (enc g S))) then 0 else 1) ≤ Fintype.card (Fin n → Fin q) := by
  have henc : ∀ g : Fin n → Fin q, enc g S ≠ 0 := by
    intro g h
    have h1 := enc_card (g := g) S
    rw [h, Multiset.card_zero] at h1
    have := Multiset.card_pos.2 h0; omega
  -- the largest entry
  obtain ⟨b, hbS, hb⟩ : ∃ b ∈ S, ∀ a ∈ S, a ≤ b := by
    obtain ⟨b, hb, hb2⟩ := S.toFinset.exists_max_image id (by rw [Multiset.toFinset_nonempty]; exact h0)
    exact ⟨b, Multiset.mem_toFinset.1 hb, fun a ha => hb2 a (Multiset.mem_toFinset.2 ha)⟩
  by_cases hbn : b + 1 < n
  swap
  · have : ∀ g : Fin n → Fin q, (if Btw S (dec g (F (enc g S))) then 0 else 1) = 0 := by
      intro g; rw [if_pos]; by_contra he
      exact hbn (err_mt h0 hS (hF _ (henc g)) hb hbS he).1
    simp [this]
  have h1 : ∑ g : Fin n → Fin q, (if Btw S (dec g (F (enc g S))) then 0 else 1) ≤ ∑ g : Fin n → Fin q, if Mt g (F (enc g S)) (b+1) then 1 else 0 := by
    refine sum_le_sum fun g _ => ?_
    split_ifs with h1 h2 h2
    · omega
    · omega
    · omega
    · exact absurd (err_mt h0 hS (hF _ (henc g)) hb hbS h1).2 h2
  refine (Nat.mul_le_mul_left q h1).trans ?_
  rw [← sum_update' ⟨b+1, hbn⟩]
  have h2 : ∀ g : Fin n → Fin q, ∑ c, (if Mt (Function.update g ⟨b+1, hbn⟩ c) (F (enc (Function.update g ⟨b+1, hbn⟩ c) S)) (b+1) then 1 else 0) ≤ 1 := by
    intro g
    have e1 : ∀ c, enc (Function.update g ⟨b+1, hbn⟩ c) S = enc g S := by
      intro c; unfold enc
      have e2 : ∀ a ∈ S, pv (Function.update g ⟨b+1, hbn⟩ c) (a+1) = pv g (a+1) := fun a ha => pv_update _ _ _ _ (by have := hb a ha; show a + 1 ≤ b + 1; omega)
      rw [Multiset.map_congr rfl fun a ha => show lo (Function.update g ⟨b+1, hbn⟩ c) a = lo g a by unfold lo; rw [e2 a ha],
        Multiset.map_congr rfl fun a ha => show hi (Function.update g ⟨b+1, hbn⟩ c) a = hi g a by unfold hi; rw [e2 a ha]]
    rw [← card_filter, card_le_one]
    intro c hc c' hc'
    rw [mem_filter, e1] at hc hc'
    have h3 := hc.2; have h4 := hc'.2
    unfold Mt at h3 h4
    rw [h3] at h4
    have pvs : ∀ g' : Fin n → Fin q, pv g' (b+1+1) = pv g' (b+1) * (q+2) + (if h : b+1 < n then (g' ⟨b+1, h⟩ : ℕ) + 1 else 1) := fun _ => rfl
    rw [pvs, pvs, pv_update _ _ _ _ le_rfl, pv_update _ _ _ _ le_rfl, dif_pos hbn, dif_pos hbn, Function.update_self, Function.update_self] at h4
    exact Fin.ext (by omega)
  refine (sum_le_sum fun g _ => h2 g).trans ?_
  rw [sum_const, card_univ, smul_eq_mul, mul_one]
end
/-! ### All levels -/
/-- alphabet sizes -/
def qq (h : ℕ) : ℕ := 2^(h+3)
/-- number of strings at each level -/
def NN : ℕ → ℕ
  | 0 => 2
  | h+1 => (qq h + 2)^(NN h)
/-- the random strings of the first `h` levels -/
def Om : ℕ → Type
  | 0 => Unit
  | h+1 => (Fin (NN h) → Fin (qq h)) × Om h
noncomputable instance omF : ∀ h, Fintype (Om h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h+1 => by haveI := omF h; exact inferInstanceAs (Fintype ((Fin (NN h) → Fin (qq h)) × Om h))
/-- the two chains of multisets -/
def UU : ∀ h, Om h → Multiset ℕ
  | 0, _ => {0}
  | h+1, ω => enc ω.1 (UU h ω.2)
def VU : ∀ h, Om h → Multiset ℕ
  | 0, _ => {1}
  | h+1, ω => enc ω.1 (VU h ω.2)
lemma UU_facts : ∀ h (ω : Om h), (UU h ω).card = 2^h ∧ (VU h ω).card = 2^h ∧ (∀ a ∈ UU h ω, a < NN h) ∧ (∀ a ∈ VU h ω, a < NN h) ∧ Adj (UU h ω) (VU h ω)
  | 0, ω => by
    refine ⟨rfl, rfl, ?_, ?_, rfl, fun τ => ?_⟩
    · intro a ha; rw [show UU 0 ω = {0} from rfl, Multiset.mem_singleton] at ha; rw [ha]; simp [NN]
    · intro a ha; rw [show VU 0 ω = {1} from rfl, Multiset.mem_singleton] at ha; rw [ha]; simp [NN]
    · rw [show UU 0 ω = {0} from rfl, show VU 0 ω = {1} from rfl]
      rw [← Multiset.cons_zero, ← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
      constructor <;> split_ifs <;> omega
  | h+1, ω => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := UU_facts h ω.2
    refine ⟨?_, ?_, enc_lt a3, enc_lt a4, adj_enc a3 a4 a5⟩
    · show (enc ω.1 (UU h ω.2)).card = _; rw [enc_card, a1, pow_succ]; ring
    · show (enc ω.1 (VU h ω.2)).card = _; rw [enc_card, a2, pow_succ]; ring
/-- the probability of agreement -/
noncomputable def rr : ℕ → ℝ
  | 0 => 0
  | h+1 => rr h + 2 / qq h
lemma rr_lt (h : ℕ) : rr h + 2 / 2^(h+2) ≤ 1/2 := by
  induction h with
  | zero => norm_num [rr]
  | succ h ih =>
    have : rr (h+1) + 2 / 2^(h+1+2) = rr h + 2/2^(h+2) := by
      simp only [rr, qq]; push_cast; rw [show h+1+2 = h+3 by ring, show h+3 = (h+2)+1 by ring, pow_succ]; field_simp; ring
    rw [this]; exact ih
/-- **Lemma 5.** A choice between the extremes agrees on the two chains at most half of the time. -/
theorem agree : ∀ h (F : Multiset ℕ → ℕ), (∀ T, T ≠ 0 → Btw T (F T)) → (∑ ω : Om h, if F (UU h ω) = F (VU h ω) then (1:ℝ) else 0) ≤ rr h * Fintype.card (Om h)
  | 0, F, hF => by
    have h1 : ∀ ω : Om 0, F (UU 0 ω) ≠ F (VU 0 ω) := by
      intro ω
      rw [show UU 0 ω = {0} from rfl, show VU 0 ω = {1} from rfl]
      obtain ⟨a, ha, b, hb, h1, h2⟩ := hF {0} (by simp)
      obtain ⟨a', ha', b', hb', h1', h2'⟩ := hF {1} (by simp)
      rw [Multiset.mem_singleton] at ha hb ha' hb'; omega
    simp [h1, rr]
  | h+1, F, hF => by
    have ne : ∀ {S : Multiset ℕ}, S.card = 2^h → S ≠ 0 := by
      intro S hS h0; rw [h0, Multiset.card_zero] at hS; have : 0 < 2^h := by positivity
      omega
    have qpos : (0:ℝ) < qq h := by unfold qq; positivity
    have cardE : (Fintype.card (Om (h+1)) : ℝ) = Fintype.card (Fin (NN h) → Fin (qq h)) * Fintype.card (Om h) := by
      have : Fintype.card (Om (h+1)) = Fintype.card (Fin (NN h) → Fin (qq h)) * Fintype.card (Om h) := Fintype.card_prod _ _
      rw [this]; push_cast; ring
    have sumE : (∑ ω : Om (h+1), if F (UU (h+1) ω) = F (VU (h+1) ω) then (1:ℝ) else 0) =
        ∑ g : Fin (NN h) → Fin (qq h), ∑ ω : Om h, if F (enc g (UU h ω)) = F (enc g (VU h ω)) then (1:ℝ) else 0 :=
      Fintype.sum_prod_type (fun p : (Fin (NN h) → Fin (qq h)) × Om h => if F (enc p.1 (UU h p.2)) = F (enc p.1 (VU h p.2)) then (1:ℝ) else 0)
    obtain ⟨er, her⟩ : ∃ er : (Fin (NN h) → Fin (qq h)) → Multiset ℕ → ℝ, er = fun g S => if Btw S (dec g (F (enc g S))) then 0 else 1 := ⟨_, rfl⟩
    have errS : ∀ S : Multiset ℕ, S.card = 2^h → (∀ a ∈ S, a < NN h) → ∑ g, er g S ≤ Fintype.card (Fin (NN h) → Fin (qq h)) / qq h := by
      intro S h1 h2
      rw [le_div_iff₀ qpos, mul_comm]
      have := err_count (q := qq h) (F := F) (ne h1) h2 hF
      have h3 : ((qq h * ∑ g : Fin (NN h) → Fin (qq h), (if Btw S (dec g (F (enc g S))) then 0 else 1) : ℕ) : ℝ) ≤ Fintype.card (Fin (NN h) → Fin (qq h)) := by exact_mod_cast this
      rw [her]; push_cast at h3 ⊢; exact h3
    have point : ∀ g (ω : Om h), (if F (enc g (UU h ω)) = F (enc g (VU h ω)) then (1:ℝ) else 0) ≤ (if down F g (UU h ω) = down F g (VU h ω) then (1:ℝ) else 0) + er g (UU h ω) + er g (VU h ω) := by
      intro g ω
      have p1 : ∀ S, 0 ≤ er g S := fun S => by rw [her]; dsimp only; split_ifs <;> norm_num
      have p0 : (0:ℝ) ≤ if down F g (UU h ω) = down F g (VU h ω) then (1:ℝ) else 0 := by split_ifs <;> norm_num
      by_cases h1 : F (enc g (UU h ω)) = F (enc g (VU h ω))
      swap
      · rw [if_neg h1]; linarith [p1 (UU h ω), p1 (VU h ω)]
      rw [if_pos h1]
      by_cases h2 : Btw (UU h ω) (dec g (F (enc g (UU h ω))))
      swap
      · have : er g (UU h ω) = 1 := by rw [her]; exact if_neg h2
        linarith [p1 (VU h ω)]
      by_cases h3 : Btw (VU h ω) (dec g (F (enc g (VU h ω))))
      swap
      · have : er g (VU h ω) = 1 := by rw [her]; exact if_neg h3
        linarith [p1 (UU h ω)]
      have : down F g (UU h ω) = down F g (VU h ω) := by
        unfold down; rw [if_pos h2, if_pos h3, h1]
      rw [if_pos this]; linarith [p1 (UU h ω), p1 (VU h ω)]
    rw [sumE, cardE]
    refine (sum_le_sum fun g _ => sum_le_sum fun ω _ => point g ω).trans ?_
    simp only [sum_add_distrib]
    have t1 : ∑ g : Fin (NN h) → Fin (qq h), ∑ ω : Om h, (if down F g (UU h ω) = down F g (VU h ω) then (1:ℝ) else 0) ≤ Fintype.card (Fin (NN h) → Fin (qq h)) * (rr h * Fintype.card (Om h)) := by
      refine (sum_le_sum fun g _ => agree h (down F g) fun T hT => btw_down F g hT).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    have t2 : ∀ W : Om h → Multiset ℕ, (∀ ω, (W ω).card = 2^h ∧ ∀ a ∈ W ω, a < NN h) → ∑ g : Fin (NN h) → Fin (qq h), ∑ ω : Om h, er g (W ω) ≤ Fintype.card (Om h) * (Fintype.card (Fin (NN h) → Fin (qq h)) / qq h) := by
      intro W hW
      rw [sum_comm]
      refine (sum_le_sum fun ω _ => errS (W ω) (hW ω).1 (hW ω).2).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    have t3 := t2 (UU h) fun ω => ⟨(UU_facts h ω).1, (UU_facts h ω).2.2.1⟩
    have t4 := t2 (VU h) fun ω => ⟨(UU_facts h ω).2.1, (UU_facts h ω).2.2.2.1⟩
    refine (add_le_add (add_le_add t1 t3) t4).trans (le_of_eq ?_)
    simp only [rr]; field_simp; ring
end OrderedCuts
