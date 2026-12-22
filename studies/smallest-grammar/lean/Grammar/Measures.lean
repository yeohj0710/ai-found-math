import Grammar.Sanity

namespace Grammar
open Finset
variable {α : Type} {T : List α}

def sub (T : List α) (a k : ℕ) := (T.drop a).take k

theorem sub_infix (T : List α) (a k : ℕ) : sub T a k <:+: T :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem sub_length {a k : ℕ} (h : a+k ≤ T.length) : (sub T a k).length = k := by
  simp [sub, Nat.min_eq_left (show k ≤ T.length - a by omega)]

theorem sub_sub (T : List α) {a k i l : ℕ} (h : i+l ≤ k) :
    sub (sub T a k) i l = sub T (a+i) l := by
  simp [sub, List.drop_take, List.take_take, Nat.min_eq_left (show l ≤ k-i by omega)]

theorem infix_pos {w : List α} (h : w <:+: T) :
    ∃ a, a + w.length ≤ T.length ∧ sub T a w.length = w := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨l.length, by simp, by simp [sub]⟩

theorem full_attractor (T : List α) : IsAttractor T (range T.length) := by
  intro w hw h
  obtain ⟨a, ha, he⟩ := infix_pos h
  have := List.length_pos_iff.mpr hw
  exact ⟨a,he,a,mem_range.mpr (by omega),le_rfl,by omega⟩

theorem gamma_spec (T : List α) : ∃ Γ, IsAttractor T Γ ∧ Γ.card = gamma T :=
  Nat.sInf_mem (s := {k | ∃ Γ, IsAttractor T Γ ∧ Γ.card = k}) ⟨_,_,full_attractor T,rfl⟩

theorem gamma_le {Γ} (h : IsAttractor T Γ) : gamma T ≤ Γ.card :=
  Nat.sInf_le ⟨_,h,rfl⟩

theorem gamma_length (T : List α) : gamma T ≤ T.length := by
  simpa using gamma_le (full_attractor T)

def factors (T : List α) (k : ℕ) := {w : List α | w <:+: T ∧ w.length = k}

open Classical in
theorem factor_cover (k : ℕ) (hk : 0 < k) {Γ} (h : IsAttractor T Γ) :
    factors T k ⊆ ↑((Γ ×ˢ range k).image fun p => sub T (p.1-p.2) k) := by
  rintro w ⟨hw, rfl⟩
  obtain ⟨b,he,p,hp,hb,hl⟩ := h w (List.length_pos_iff.mp hk) hw
  exact mem_image.mpr ⟨(p,p-b),mem_product.mpr ⟨hp,mem_range.mpr (by omega)⟩,
    by simpa [show p-(p-b) = b by omega, sub] using he⟩

theorem factors_finite (T : List α) {k : ℕ} (hk : 0 < k) : (factors T k).Finite := by
  classical
  exact (finite_toSet _).subset (factor_cover k hk (full_attractor T))

theorem distinct_le (T : List α) {k : ℕ} (hk : 0 < k) :
    distinct T k ≤ gamma T * k := by
  classical
  obtain ⟨Γ,h,rfl'⟩ := gamma_spec T
  have H := Set.ncard_le_ncard (factor_cover k hk h)
  rw [Set.ncard_coe_finset] at H
  exact (H.trans card_image_le).trans (by simp [rfl'])

theorem ratio_le (T : List α) (k : ℕ) : (distinct T k : ℝ) / k ≤ gamma T := by
  by_cases h : k = 0
  · simp [h]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < k)).mpr
  exact_mod_cast distinct_le T (Nat.pos_of_ne_zero h)

theorem delta_le_gamma (T : List α) : delta T ≤ gamma T :=
  ciSup_le (ratio_le T)

theorem ratio_delta (T : List α) (k : ℕ) : (distinct T k : ℝ) / k ≤ delta T :=
  le_ciSup (f := fun i : ℕ => (distinct T i : ℝ) / i)
    ⟨gamma T, by rintro _ ⟨i,rfl⟩; exact ratio_le T i⟩ k

theorem distinct_delta (T : List α) {k : ℕ} (hk : 0 < k) :
    (distinct T k : ℝ) ≤ delta T * k :=
  (div_le_iff₀ (by positivity)).mp (ratio_delta T k)

theorem one_delta (h : T ≠ []) : 1 ≤ delta T := by
  have H : 0 < distinct T 1 :=
    (Set.ncard_pos (factors_finite T (by decide : 0 < 1))).mpr
      ⟨_, sub_infix T 0 1, sub_length (by have := List.length_pos_iff.mpr h; omega)⟩
  have D := distinct_delta T (by decide : 0 < 1)
  simp only [Nat.cast_one,mul_one] at D
  exact le_trans (by exact_mod_cast Nat.succ_le_of_lt H) D

theorem delta_length (T : List α) : delta T ≤ T.length :=
  (delta_le_gamma T).trans (by exact_mod_cast gamma_length T)


/-- A leftmost occurrence of length k. -/
def FirstAt (T : List α) (b k : ℕ) : Prop :=
  b+k ≤ T.length ∧ ∀ c, sub T c k = sub T b k → b ≤ c

theorem exists_first {w : List α} (h : w <:+: T) :
    ∃ b, FirstAt T b w.length ∧ sub T b w.length = w := by
  classical
  have he := infix_pos h
  obtain ⟨hb,hw⟩ := Nat.find_spec he
  refine ⟨_,⟨hb,fun c hc => ?_⟩,hw⟩
  by_cases hle : c+w.length ≤ T.length
  · exact Nat.find_min' he ⟨hle,hc.trans hw⟩
  · omega

theorem FirstAt.extend {b k a m : ℕ} (h : FirstAt T b k)
    (ha : a ≤ b) (hk : b+k ≤ a+m) (hm : a+m ≤ T.length) : FirstAt T a m := by
  refine ⟨hm,fun c he => ?_⟩
  have H : sub (sub T c m) (b-a) k = sub (sub T a m) (b-a) k := by rw [he]
  rw [sub_sub _ (by omega), sub_sub _ (by omega), show a+(b-a)=b by omega] at H
  have := h.2 _ H
  omega

theorem first_count {k : ℕ} (hk : 0 < k) {S : Finset ℕ}
    (h : ∀ b ∈ S, FirstAt T b k) : S.card ≤ distinct T k := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (t := factors T k) (fun b => sub T b k)
    (fun b hb => ⟨sub_infix _ _ _, sub_length (h b hb).1⟩) ?_ (factors_finite T hk)
  intro b hb c hc he
  exact le_antisymm ((h b hb).2 _ he.symm) ((h c hc).2 _ he)

end Grammar
