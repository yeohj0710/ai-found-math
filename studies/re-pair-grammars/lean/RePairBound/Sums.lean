import RePairBound.Losses
import RePairBound.Bounds

/-! Phases, the sum of all missed cuts, and the sums over copies. -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ}
/-- levels of the counts, also monotone -/
lemma levels3 (H : Run w n R) {M : ℕ} (hM : 2 ≤ M) : ∃ lev : ℕ → ℕ, (∀ t < R, lev t < 2*M*(Nat.log 2 n.toNat + 1) + 2) ∧ (∀ s < R, ∀ t < R, lev s = lev t → M * H.f s ≤ (M+1) * H.f t) ∧ ∀ s t, s ≤ t → t < R → lev t ≤ lev s := by
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨c, hc⟩ : ∃ c, c = Real.log (1+1/M) := ⟨_, rfl⟩
  have cl : 1/(2*M:ℝ) ≤ c := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1+1/M by positivity)
    rw [← hc] at h1
    have h2 : 1 - (1+1/(M:ℝ))⁻¹ = 1/(M+1) := by field_simp; ring
    rw [h2] at h1
    refine le_trans ?_ h1
    have : (2:ℝ) ≤ M := by exact_mod_cast hM
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) cl
  have fp : ∀ t < R, (1:ℝ) ≤ H.f t := fun t ht => by exact_mod_cast H.pos t ht
  refine ⟨fun t => ⌊Real.log (H.f t) / c⌋₊, fun t ht => ?_, fun s hs t ht h => ?_, fun s t hst ht => Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log (by have := fp t ht; linarith) (by exact_mod_cast H.f_anti hst ht)) c0.le)⟩
  · have hn := H.n1
    have fn : H.f t ≤ n.toNat := by
      have h1 := H.E_step ht
      have h2 := H.sum_f (Nat.zero_le t) ht.le
      have h3 : H.E 0 ≤ n.toNat := by unfold Run.E; rw [H.C0, Int.card_Icc]; omega
      omega
    have l1 : Real.log (H.f t) ≤ Nat.log 2 n.toNat + 1 := by
      have a1 : (H.f t : ℝ) ≤ 2^(Nat.log 2 n.toNat + 1) := by exact_mod_cast fn.trans (Nat.lt_pow_succ_log_self (by norm_num) _).le
      have a2 := Real.log_le_log (by have := fp t ht; linarith) a1
      rw [Real.log_pow] at a2
      have a3 := Real.log_two_lt_d9
      push_cast at a2
      have : (0:ℝ) ≤ Nat.log 2 n.toNat + 1 := by positivity
      nlinarith
    have l2 : Real.log (H.f t) / c ≤ 2*M*(Nat.log 2 n.toNat + 1) := by
      rw [div_le_iff₀ c0]
      have : (1:ℝ) ≤ 2*M*c := by rw [div_le_iff₀ (by positivity)] at cl; linarith
      have : (0:ℝ) ≤ Nat.log 2 n.toNat + 1 := by positivity
      nlinarith
    have l3 := Nat.floor_le (Real.log_nonneg (fp t ht) |> fun h => div_nonneg h c0.le)
    have : ((⌊Real.log (H.f t) / c⌋₊ : ℕ) : ℝ) ≤ ((2*M*(Nat.log 2 n.toNat + 1) : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_le.1 this
    show ⌊Real.log (H.f t) / c⌋₊ < _; omega
  · have h' : ⌊Real.log (H.f s) / c⌋₊ = ⌊Real.log (H.f t) / c⌋₊ := h
    have a1 := Nat.lt_floor_add_one (Real.log (H.f s) / c)
    have a2 := Nat.floor_le (div_nonneg (Real.log_nonneg (fp t ht)) c0.le)
    rw [h'] at a1
    have a3 : Real.log (H.f s) / c < Real.log (H.f t) / c + 1 := by linarith
    have a4 : Real.log (H.f s) < Real.log (H.f t) + c := by
      have := mul_lt_mul_of_pos_right a3 c0; rwa [add_mul, div_mul_cancel₀ _ c0.ne', div_mul_cancel₀ _ c0.ne', one_mul] at this
    have p1 := fp s hs; have p2 := fp t ht
    rw [hc, ← Real.log_mul (by linarith) (by positivity)] at a4
    have a5 := (Real.log_lt_log_iff (by linarith) (by positivity)).1 a4
    have : (M:ℝ) * H.f s ≤ (M+1) * H.f t := by
      have := mul_lt_mul_of_pos_left a5 M0
      have e : (M:ℝ) * (H.f t * (1+1/M)) = (M+1)*H.f t := by field_simp
      linarith
    exact_mod_cast this

/-- phases in which the count changes little -/
lemma phases (H : Run w n R) {M u j : ℕ} (hM : 2 ≤ M) (hj : j < R) : ∃ st : ℕ → ℕ, (∀ t < j, st t ≤ t) ∧ (∀ t < j, ∀ t', st t ≤ t' → t' ≤ t → st t' = st t) ∧
    ((range j).image st).card ≤ u + (2*M*(Nat.log 2 n.toNat + 1) + 2) ∧ ∀ t < j, (t < u → st t = t) ∧ (u ≤ t → M * H.f (st t) ≤ (M+1) * H.f t) := by
  obtain ⟨lev, lv1, lv2, lv3⟩ := levels3 H hM
  have ex : ∀ l, ∃ g, (∃ s, u ≤ s ∧ lev s = l) → u ≤ g ∧ lev g = l ∧ ∀ s, u ≤ s → lev s = l → g ≤ s := by
    intro l
    by_cases h : ∃ s, u ≤ s ∧ lev s = l
    · exact ⟨Nat.find h, fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun s h1 h2 => Nat.find_min' h ⟨h1, h2⟩⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using ex
  have e1 : ∀ t, t < u → (if t < u then t else g (lev t)) = t := fun t h => if_pos h
  have e2 : ∀ t, u ≤ t → (if t < u then t else g (lev t)) = g (lev t) := fun t h => if_neg (by omega)
  refine ⟨fun t => if t < u then t else g (lev t), fun t ht => ?_, fun t ht t' h1 h2 => ?_, ?_, fun t ht => ⟨e1 t, fun h => ?_⟩⟩
  · show (if t < u then t else g (lev t)) ≤ t
    rcases lt_or_ge t u with h | h
    · rw [e1 t h]
    · rw [e2 t h]; exact (hg (lev t) ⟨t, h, rfl⟩).2.2 t h rfl
  · show (if t' < u then t' else g (lev t')) = (if t < u then t else g (lev t))
    have h1 : (if t < u then t else g (lev t)) ≤ t' := h1
    rcases lt_or_ge t u with h | h
    · rw [e1 t h] at h1 ⊢; rw [show t' = t by omega, e1 t h]
    · rw [e2 t h] at h1 ⊢
      obtain ⟨g1, g2, g3⟩ := hg (lev t) ⟨t, h, rfl⟩
      rw [e2 t' (by omega)]
      have := lv3 _ _ h1 (by omega); have := lv3 _ _ h2 (by omega)
      rw [show lev t' = lev t by omega]
  · have : ((range j).image fun t => if t < u then t else g (lev t)) ⊆ range u ∪ (range (2*M*(Nat.log 2 n.toNat + 1) + 2)).image g := by
      intro x hx; obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      have ht := mem_range.1 ht
      show (if t < u then t else g (lev t)) ∈ _
      rw [mem_union, mem_range]
      rcases lt_or_ge t u with h | h
      · rw [e1 t h]; exact Or.inl h
      · rw [e2 t h]; exact Or.inr (mem_image_of_mem _ (mem_range.2 (lv1 t (by omega))))
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add (card_range u).le (card_image_le.trans (card_range _).le)))
  · show M * H.f (if t < u then t else g (lev t)) ≤ _
    rw [e2 t h]
    obtain ⟨g1, g2, g3⟩ := hg (lev t) ⟨t, h, rfl⟩
    have := g3 t h rfl
    exact lv2 _ (by omega) t (by omega) g2
/-- the same count twice, for any decision procedures -/
lemma swap_card' {ι κ : Type*} (S : Finset ι) (T : Finset κ) (P : ι → κ → Prop) [∀ a b, Decidable (P a b)] : ∑ a ∈ S, (T.filter fun b => P a b).card = ∑ b ∈ T, (S.filter fun a => P a b).card := by
  simp only [card_filter]; exact sum_comm
variable {H : Run w n R} {B : Hier w n G}
/-- all missed cuts -/
lemma missed_sum (H : Run w n R) {M u j : ℕ} (hj : j < R) (hu : u ≤ j) {st : ℕ → ℕ} (s1 : ∀ t < j, st t ≤ t) (s4 : ∀ t < j, (t < u → st t = t) ∧ (u ≤ t → M * H.f (st t) ≤ (M+1) * H.f t)) :
    M * ∑ t ∈ range j, (Mis H (st t) t).card ≤ 2 * H.E u := by
  have h1 : ∀ t ∈ range j, M * (Mis H (st t) t).card ≤ if u ≤ t then 2 * H.f t else 0 := by
    intro t ht; have ht := mem_range.1 ht
    have m := mis_card (H := H) (s1 t ht) (by omega)
    obtain ⟨a, b⟩ := s4 t ht
    split_ifs with h
    · have := b h; have := Nat.mul_le_mul_left M m; nlinarith
    · rw [a (by omega)] at m; rw [show (Mis H (st t) t).card = 0 by rw [a (by omega)]; omega]; simp
  rw [mul_sum]
  refine (sum_le_sum h1).trans ?_
  rw [← sum_filter]
  have : (range j).filter (fun t => u ≤ t) = Ico u j := by ext t; rw [mem_filter, mem_range, mem_Ico]; tauto
  rw [this, ← mul_sum]
  have := H.sum_f hu hj.le; omega
variable {h : ℕ} (hB : Deep B h)
include hB in
lemma sum_nu (H : Run w n R) (st : ℕ → ℕ) (j : ℕ) : ∑ U : B.V, ∑ o ∈ oc B U, ins H st j o (o+B.len U) ≤ h * ∑ t ∈ range j, (Mis H (st t) t).card := by
  unfold ins
  rw [sum_sigma', sum_comm, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have := swap_card' (univ.sigma (oc B)) (Mis H (st t) t) (fun k z => k.2 < z ∧ z < k.2 + B.len k.1)
  rw [this, mul_comm]
  exact sum_le_card_nsmul _ _ _ fun z _ => hB.dep z _ fun k hk => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hk; exact ⟨(mem_oc hB).1 (mem_sigma.1 h1).2, h2⟩
include hB in
lemma sum_mu (H : Run w n R) (st : ℕ → ℕ) (j : ℕ) : ∑ k ∈ univ.sigma B.refs, ∑ o ∈ oc B k.1, ins H st j (o+k.2.1) (o+k.2.1+B.len k.2.2) ≤ h * ∑ t ∈ range j, (Mis H (st t) t).card := by
  unfold ins
  rw [sum_sigma', sum_comm, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have := swap_card' ((univ.sigma B.refs).sigma fun k => oc B k.1) (Mis H (st t) t) (fun k z => k.2+k.1.2.1 < z ∧ z < k.2+k.1.2.1 + B.len k.1.2.2)
  rw [this, mul_comm]
  refine sum_le_card_nsmul _ _ _ fun z _ => ?_
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ((univ.sigma B.refs).sigma fun k => oc B k.1).filter fun k => k.2+k.1.2.1 < z ∧ z < k.2+k.1.2.1 + B.len k.1.2.2 := ⟨_, rfl⟩
  rw [← hQ]
  have mQ : ∀ k ∈ Q, k.1.2 ∈ B.refs k.1.1 ∧ k.2 ∈ B.Occ k.1.1 ∧ k.2+k.1.2.1 < z ∧ z < k.2+k.1.2.1 + B.len k.1.2.2 := by
    intro k hk; rw [hQ] at hk; obtain ⟨h1, h2⟩ := mem_filter.1 hk
    obtain ⟨h3, h4⟩ := mem_sigma.1 h1
    exact ⟨(mem_sigma.1 h3).2, (mem_oc hB).1 h4, h2⟩
  have inj : Set.InjOn (fun k : (Σ _ : (Σ v : B.V, ℤ × B.V), ℤ) => (⟨k.1.2.2, k.2+k.1.2.1⟩ : Σ _ : B.V, ℤ)) Q := by
    rintro ⟨⟨v, r⟩, o⟩ hk ⟨⟨v', r'⟩, o'⟩ hk' e
    obtain ⟨a1, a2, a3, a4⟩ := mQ _ hk; obtain ⟨b1, b2, b3, b4⟩ := mQ _ hk'
    simp only [Sigma.mk.injEq, heq_eq_eq] at e a1 a2 a3 a4 b1 b2 b3 b4
    obtain ⟨rfl, rfl, rfl⟩ := hB.par v v' r r' o o' a1 b1 a2 b2 e.1 (by omega) e.2
    rfl
  rw [← card_image_of_injOn inj]
  refine hB.dep z _ fun k hk => ?_
  obtain ⟨k', hk', rfl⟩ := mem_image.1 hk
  obtain ⟨a1, a2, a3⟩ := mQ k' hk'
  exact ⟨(B.ref _ _ a1).2.2.2 _ a2, a3⟩
end RP
