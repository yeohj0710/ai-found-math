import DirectedDecomposition.Parameters

/-! The rounds and the decomposition theorem `netdecomp` (section 7). -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]
variable {k ξ : ℕ} {H K C : ℝ} {g : ℕ}

/-- level of the balls of colour `a` when the colours in `A` have been treated in round `T` -/
noncomputable def lev (T : ℕ) (A : Finset ι) (a : ι) : ℕ := if a ∈ A then T + 1 else T
/-- share of the pair budget that may be used -/
noncomputable def yy (k : ℕ) (A : Finset ι) (a : ι) : ℝ := (if a ∈ A then 1/4 else 1/2) * (1 + A.card / k)

/-- the state inside round `T` -/
structure Sta (G : V → V → Prop) (k ξ : ℕ) (K : ℝ) (g T : ℕ) (A : Finset ι) (F : ι → Finset V) (β : ι → V → Finset V) : Prop where
  emp : FB F univ = ∅
  size : ∀ B, ((FB F B).card : ℝ) ≤ (1 + (A.card:ℝ) / k) * nz K (Fintype.card V) g T B.card
  spl : ∀ a, Split G (HL G g (β a) (bT g (lev T A a))) univ (F a)
  pairs : ∀ a B₁ B₂, a ∉ B₁ → a ∉ B₂ → pr (β a) (FB F B₁) (FB F B₂) ≤
    yy k A a / 2^ξ * (mz k ξ K (Fintype.card V) g (lev T A a) B₁.card * mz k ξ K (Fintype.card V) g (lev T A a) B₂.card)
  small : ∀ a, lev T A a = 0 ∨ ∀ v, ((β a v).card : ℝ) ≤ Fintype.card V / 2^(2 * w0 k * lev T A a + 1)

lemma FB_empty (F : ι → Finset V) : FB F ∅ = univ := by simp [FB]

theorem Sta.step {G : V → V → Prop} (S : Con k ξ H K C (Fintype.card V) g) (hk : Fintype.card ι = k)
    (hξ : (1 + 2^k + 3 * (k * (2^k * 2^k)) : ℝ) ≤ 2^ξ) {T : ℕ} (hT : (2:ℝ)^(2 * w0 k * T) ≤ Fintype.card V)
    {A : Finset ι} {c : ι} (hc : c ∉ A) {F : ι → Finset V} {β : ι → V → Finset V} (s : Sta G k ξ K g T A F β) :
    ∃ F' β', Sta G k ξ K g T (insert c A) F' β' := by
  have hk1 : (1:ℝ) ≤ k := by have := S.hk; exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0:ℝ) < k := by linarith
  have hAc : A.card + 1 ≤ k := by
    have := card_le_univ (insert c A); rw [card_insert_of_notMem hc, hk] at this; exact this
  have hAr : (A.card:ℝ) + 1 ≤ k := by exact_mod_cast hAc
  have hA0 : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
  have hs0 : 0 ≤ (A.card:ℝ) / k := by positivity
  have hs1 : ((A.card:ℝ) + 1) / k ≤ 1 := by rw [div_le_one hk0]; exact hAr
  have hs2 : ((A.card:ℝ) + 1) / k = A.card / k + 1 / k := add_div _ _ _
  have hk2 : 0 < 1 / (k:ℝ) := by positivity
  have hci : ((insert c A).card : ℝ) = A.card + 1 := by rw [card_insert_of_notMem hc]; push_cast; rfl
  have hyb : ∀ a, 0 ≤ yy k A a ∧ yy k A a ≤ 1 := by
    intro a; unfold yy; split_ifs <;> constructor <;> nlinarith
  have hlevc : lev T A c = T := by simp [lev, hc]
  have hNK := S.numK hT (x := 1 + (A.card:ℝ)/k) (x' := 1 + ((A.card:ℝ) + 1)/k) (y := yy k A c) (by linarith) (by linarith) (by linarith) (hyb c).1 (hyb c).2
  have hstep := kstep (c := c) (F := F) (β := β)
    (q := fun a i j => yy k A a / 2^ξ * (mz k ξ K (Fintype.card V) g (lev T A a) i * mz k ξ K (Fintype.card V) g (lev T A a) j))
    (q' := fun a i j => yy k (insert c A) a / 2^ξ * (mz k ξ K (Fintype.card V) g (lev T A a) i * mz k ξ K (Fintype.card V) g (lev T A a) j))
    (bp := fun a i j => mz k ξ K (Fintype.card V) g (lev T A a) i * mz k ξ K (Fintype.card V) g (lev T A a) j / (16 * k * 2^ξ))
    (by simp only [hlevc]; exact hNK) hk hξ s.emp s.size (by have := s.spl c; rwa [hlevc] at this)
    (by
      intro a ha
      refine S.numP hT (T' := lev T A a) (by unfold lev; split_ifs <;> omega) (by unfold lev; split_ifs <;> omega) (by linarith) (by linarith) (by linarith) (by linarith) (hyb a).1 (hyb a).2 ?_
      unfold yy
      rw [hci]
      have e : 1 / (4 * (k:ℝ)) = 1 / 4 * (1 / k) := by field_simp
      by_cases haA : a ∈ A
      · have : a ∈ insert c A := mem_insert_of_mem haA
        simp only [haA, this, if_true]; rw [e, hs2]; linarith
      · have : a ∉ insert c A := fun h => (mem_insert.mp h).elim ha haA
        simp only [haA, this, if_false]; rw [e, hs2]; linarith)
    s.pairs
  obtain ⟨Fc, βc, r1, r2, r3, r4, r5, r6⟩ := hstep
  refine ⟨Function.update F c Fc, Function.update β c βc, r1, ?_, ?_, ?_, ?_⟩
  · intro B; rw [hci]; exact r2 B
  · intro a
    by_cases hac : a = c
    · subst hac
      rw [Function.update_self, Function.update_self]
      have : lev T (insert a A) a = T + 1 := by simp [lev]
      rw [this]; exact r3
    · rw [Function.update_of_ne hac, Function.update_of_ne hac]
      have : lev T (insert c A) a = lev T A a := by simp [lev, hac]
      rw [this]; exact s.spl a
  · intro a B₁ B₂ h1 h2
    by_cases hac : a = c
    · subst hac
      rw [Function.update_self]
      have e : lev T (insert a A) a = T + 1 := by simp [lev]
      rw [e]
      have hb := pr_le_of (β := βc) (X := FB (Function.update F a Fc) B₁) (Z := FB (Function.update F a Fc) B₂) (r4 B₂ h2)
      have p1 := S.npos (T := T) B₁.card; have p2 := S.npos (T := T) B₂.card
      have z1 := S.nz_le (T := T) B₁.card; have z2 := S.nz_le (T := T) B₂.card
      have hX1 : (1:ℝ) ≤ 2^ξ := one_le_pow₀ (by norm_num)
      have p1' := S.npos (T := T+1) B₁.card; have p2' := S.npos (T := T+1) B₂.card
      have w1 : (ww k B₁.card + ww k B₂.card) * (T+1) ≤ 2 * w0 k * (T+1) := Nat.mul_le_mul_right _ (by have := ww_le k B₁.card; have := ww_le k B₂.card; omega)
      have hpw : (2:ℝ)^((ww k B₁.card + ww k B₂.card) * (T+1)) ≤ 2^(2 * w0 k * (T+1)) := pow_le_pow_right₀ (by norm_num) w1
      calc _ ≤ _ := hb
        _ ≤ ((1 + (A.card:ℝ)/k) * nz K (Fintype.card V) g T B₁.card) * (nz K (Fintype.card V) g T B₂.card / 2^(e1 k T)) := by
            gcongr; exact r5 B₁ h1
        _ ≤ (2 * nz K (Fintype.card V) g T B₁.card) * (nz K (Fintype.card V) g T B₂.card / 2^(e1 k T)) := by
            gcongr; linarith
        _ = (nz K (Fintype.card V) g T B₁.card * nz K (Fintype.card V) g T B₂.card) / 2^(2 * w0 k * (T+1)) := by
            unfold e1; rw [pow_succ]; field_simp
        _ ≤ (nz K (Fintype.card V) g (T+1) B₁.card * nz K (Fintype.card V) g (T+1) B₂.card) / 2^((ww k B₁.card + ww k B₂.card) * (T+1)) := by gcongr
        _ ≤ (nz K (Fintype.card V) g (T+1) B₁.card * nz K (Fintype.card V) g (T+1) B₂.card) / 2^((ww k B₁.card + ww k B₂.card) * (T+1)) * 2^ξ := by
            refine le_mul_of_one_le_right ?_ hX1
            positivity
        _ = (1/4) / 2^ξ * (mz k ξ K (Fintype.card V) g (T+1) B₁.card * mz k ξ K (Fintype.card V) g (T+1) B₂.card) := by
            unfold mz; rw [add_mul, pow_add]; field_simp; norm_num
        _ ≤ _ := by
            have m1 := S.mpos (T := T+1) B₁.card; have m2 := S.mpos (T := T+1) B₂.card
            have : 1/4 ≤ yy k (insert a A) a := by
              unfold yy; simp only [mem_insert_self, if_true]; rw [hci]; linarith
            gcongr
    · rw [Function.update_of_ne hac]
      have : lev T (insert c A) a = lev T A a := by simp [lev, hac]
      rw [this]; exact r6 a hac B₁ B₂ h1 h2
  · intro a
    by_cases hac : a = c
    · subst hac
      right; intro v
      rw [Function.update_self]
      have e : lev T (insert a A) a = T + 1 := by simp [lev]
      rw [e]
      have := r4 ∅ (notMem_empty _) v
      rw [FB_empty, univ_inter] at this
      simpa [nz, e1] using this
    · rw [Function.update_of_ne hac]
      have : lev T (insert c A) a = lev T A a := by simp [lev, hac]
      rw [this]; exact s.small a

theorem Sta.round {G : V → V → Prop} (S : Con k ξ H K C (Fintype.card V) g) (hk : Fintype.card ι = k)
    (hξ : (1 + 2^k + 3 * (k * (2^k * 2^k)) : ℝ) ≤ 2^ξ) {T : ℕ} (hT : (2:ℝ)^(2 * w0 k * T) ≤ Fintype.card V)
    {F : ι → Finset V} {β : ι → V → Finset V} (s : Sta G k ξ K g T (∅ : Finset ι) F β) :
    ∃ F' β', Sta G k ξ K g (T+1) (∅ : Finset ι) F' β' := by
  have h : ∀ A : Finset ι, ∃ F' β', Sta G k ξ K g T A F' β' := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨F, β, s⟩
    | insert c A hc ih => obtain ⟨F', β', s'⟩ := ih; exact s'.step S hk hξ hT hc
  obtain ⟨F', β', s'⟩ := h univ
  have hk0 : (0:ℝ) < k := by have := S.hk; exact_mod_cast (by omega : 0 < k)
  have hu : ((univ : Finset ι).card : ℝ) / k = 1 := by rw [card_univ, hk]; field_simp
  have hl : ∀ a, lev T (univ : Finset ι) a = T + 1 := fun a => by simp [lev]
  have hl' : ∀ a, lev (T+1) (∅ : Finset ι) a = T + 1 := fun a => by simp [lev]
  refine ⟨F', β', s'.emp, ?_, ?_, ?_, ?_⟩
  · intro B
    simp only [card_empty, Nat.cast_zero, zero_div, add_zero, one_mul]
    have h1 := s'.size B
    rw [hu] at h1
    by_cases hB : B = ∅
    · subst hB; rw [FB_empty]; simp [nz]
    · obtain ⟨m, hm⟩ : ∃ m, B.card = m + 1 := ⟨B.card - 1, (Nat.sub_add_cancel (card_pos.mpr (nonempty_iff_ne_empty.mpr hB))).symm⟩
      rw [hm] at h1 ⊢
      have := S.nz_two (T := T) m
      linarith
  · intro a; rw [hl']; have := s'.spl a; rwa [hl] at this
  · intro a B₁ B₂ h1 h2
    have := s'.pairs a B₁ B₂ h1 h2
    rw [hl] at this; rw [hl']
    have e : yy k (univ : Finset ι) a = yy k (∅ : Finset ι) a := by
      unfold yy; rw [hu]; simp; norm_num
    rwa [e] at this
  · intro a; rw [hl']; have := s'.small a; rwa [hl] at this

theorem Sta.init {G : V → V → Prop} [Nonempty ι] (S : Con k ξ H K C (Fintype.card V) g) :
    Sta G k ξ K g 0 (∅ : Finset ι) (fun _ => ∅) (fun _ _ => univ) := by
  have hl : ∀ a, lev 0 (∅ : Finset ι) a = 0 := fun a => by simp [lev]
  have hne : ∀ B : Finset ι, B ≠ ∅ → FB (fun _ : ι => (∅ : Finset V)) B = ∅ := by
    intro B hB
    obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hB
    ext v; simp only [mem_FB, notMem_empty, iff_false]; exact fun h => h b hb
  refine ⟨hne _ univ_nonempty.ne_empty, ?_, ?_, ?_, fun a => Or.inl (hl a)⟩
  · intro B
    have h1 := S.npos (T := 0) B.card
    by_cases hB : B = ∅
    · subst hB; rw [FB_empty]; simp [nz]
    · rw [hne B hB]; simp; exact h1.le
  · intro a; exact Split.done _ (Or.inr ⟨true, fun v _ => subset_univ _⟩)
  · intro a B₁ B₂ _ _
    rw [hl]
    have h1 := S.mpos (T := 0) B₁.card; have h2 := S.mpos (T := 0) B₂.card
    have hy : yy k (∅ : Finset ι) a = 1/2 := by simp [yy]
    rw [hy]
    by_cases hB : B₁ = ∅
    · by_cases hB' : B₂ = ∅
      · subst hB; subst hB'
        rw [FB_empty]
        have : pr (fun _ => univ) (univ : Finset V) (univ : Finset V) = (Fintype.card V : ℝ) * Fintype.card V := by
          simp [pr]
        rw [this]
        have hX1 : (1:ℝ) ≤ 2^ξ := one_le_pow₀ (by norm_num)
        have e : 1/2 / 2^ξ * (mz k ξ K (Fintype.card V) g 0 (∅ : Finset ι).card * mz k ξ K (Fintype.card V) g 0 (∅ : Finset ι).card) = 2 * 2^ξ * ((Fintype.card V : ℝ) * Fintype.card V) := by
          simp [mz, nz]; field_simp
        rw [e]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      · rw [hne _ hB']
        have : pr (fun _ => univ) (FB (fun _ : ι => (∅ : Finset V)) B₁) (∅ : Finset V) = 0 := by simp [pr]
        rw [this]; positivity
    · rw [hne _ hB]
      have : pr (fun _ => univ) (∅ : Finset V) (FB (fun _ : ι => (∅ : Finset V)) B₂) = 0 := by simp [pr]
      rw [this]; positivity

/-- the constants exist -/
lemma con_exists (k : ℕ) (hk : 2 ≤ k) : ∃ (ξ : ℕ) (H K C : ℝ), (1 + 2^k + 3 * (k * (2^k * 2^k)) : ℝ) ≤ 2^ξ ∧ 0 < C ∧
    ∀ (N : ℝ) (g : ℕ), 1 ≤ N → C ≤ g → C * N ≤ (g:ℝ)^k → Con k ξ H K C N g := by
  obtain ⟨ξ, hξ⟩ := pow_unbounded_of_one_lt (1 + 2^k + 3 * (k * (2^k * 2^k)) : ℝ) (by norm_num : (1:ℝ) < 2)
  set H : ℝ := max 1 (8 * (ξ + 2 + 2 * (3 * k * 2^k)) + 10 + 16 * (3 * k * 2^k) + (2 * ξ + 4 + 4 * (3 * k * 2^k)) + (4 * (3 * k * 2^k) + 3 * k))
  set K : ℝ := max 1 (max (H^2 * 8192 * (64 * k * 2^ξ)) (2^(3 * k * 2^k) * (2^ξ)^2 * 8192))
  set C : ℝ := max 1 (max (H * 2 * 2^ξ * (64 * k * 2^ξ) * K^(k-1) * 2^26) (max (8192 * (2 * 2^ξ) * K^(k-1)) ((8192 * H * 4)^2)))
  refine ⟨ξ, H, K, C, hξ.le, lt_of_lt_of_le one_pos (le_max_left _ _), fun N g h1 h2 h3 => ?_⟩
  exact ⟨hk, le_max_left _ _, le_max_left _ _, le_max_right _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_right _ _), ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _), h2, h1, h3⟩

/-- a closed walk that avoids the cut set lies in one leaf -/
lemma walk_leaf {G : V → V → Prop} {Leaf : Finset V → Prop} {R D : Finset V} (h : Split G Leaf R D) :
    ∀ (n : ℕ) (c : ℕ → V), (∀ i ≤ n, c i ∈ R \ D) → (∀ i < n, G (c i) (c (i+1))) → c n = c 0 → ∃ S, Leaf S ∧ ∀ i ≤ n, c i ∈ S := by
  induction h with
  | done R h => intro n c hc _ _; exact ⟨R, h, fun i hi => (mem_sdiff.mp (hc i hi)).1⟩
  | cut t Q L R₂ D₁ D₂ hQL hQR hLR hno _ _ i1 i2 =>
    intro n c hc ha heq
    have hcase : ∀ i ≤ n, c i ∈ Q ∨ c i ∈ R₂ := by
      intro i hi; have := hc i hi; simp only [mem_sdiff, mem_union] at this; tauto
    have hD1 : ∀ i ≤ n, c i ∉ D₁ := by
      intro i hi; have := hc i hi; simp only [mem_sdiff, mem_union] at this; tauto
    have hD2 : ∀ i ≤ n, c i ∉ D₂ := by
      intro i hi; have := hc i hi; simp only [mem_sdiff, mem_union] at this; tauto
    have hdis : ∀ v, v ∈ Q → v ∈ R₂ → False := fun v h1 h2 => (disjoint_left.mp hQR) h1 h2
    have key : ∀ A B : Finset V, (∀ v, v ∈ A → v ∈ B → False) → (∀ i ≤ n, c i ∈ A ∨ c i ∈ B) →
        (∀ i < n, c i ∈ A → c (i+1) ∈ A) → (∀ i ≤ n, c i ∈ A) ∨ (∀ i ≤ n, c i ∈ B) := by
      intro A B hAB hc' hst
      by_cases h0 : c 0 ∈ A
      · left; intro i; induction i with
        | zero => intro _; exact h0
        | succ i ih => intro hi; exact hst i (by omega) (ih (by omega))
      · right; intro i hi
        rcases hc' i hi with hA | hB
        · exfalso
          have : ∀ j, i + j ≤ n → c (i+j) ∈ A := by
            intro j; induction j with
            | zero => intro _; exact hA
            | succ j ih => intro hj; exact hst (i+j) (by omega) (ih (by omega))
          have h1 := this (n-i) (by omega)
          rw [show i + (n-i) = n by omega, heq] at h1; exact h0 h1
        · exact hB
    have fin : (∀ i ≤ n, c i ∈ Q) ∨ (∀ i ≤ n, c i ∈ R₂) := by
      cases t with
      | true =>
        refine key Q R₂ hdis hcase ?_
        intro i hi hQ
        rcases hcase (i+1) (by omega) with h | h
        · exact h
        · exact absurd (by simpa [adj] using ha i hi) (hno _ hQ _ h)
      | false =>
        refine (key R₂ Q (fun v a b => hdis v b a) (fun i hi => (hcase i hi).symm) ?_).symm
        intro i hi hR
        rcases hcase (i+1) (by omega) with h | h
        · exact absurd (by simpa [adj] using ha i hi) (hno _ h _ hR)
        · exact h
    rcases fin with f | f
    · exact i1 n c (fun i hi => mem_sdiff.mpr ⟨f i hi, hD1 i hi⟩) ha heq
    · exact i2 n c (fun i hi => mem_sdiff.mpr ⟨f i hi, hD2 i hi⟩) ha heq

/-- there is a walk from `u` to `v` that stays in the set `S` -/
def Reach {V : Type*} (G : V → V → Prop) (S : Set V) (u v : V) : Prop :=
  ∃ (n : ℕ) (c : ℕ → V), c 0 = u ∧ c n = v ∧ (∀ i ≤ n, c i ∈ S) ∧ ∀ i < n, G (c i) (c (i+1))

lemma closed {V : Type*} {G : V → V → Prop} {S : Set V} {u v : V} (h1 : Reach G S u v) (h2 : Reach G S v u) :
    ∃ (n m : ℕ) (c : ℕ → V), m ≤ n ∧ c 0 = u ∧ c m = v ∧ c n = c 0 ∧ (∀ i ≤ n, c i ∈ S) ∧ ∀ i < n, G (c i) (c (i+1)) := by
  obtain ⟨n, c, a1, a2, a3, a4⟩ := h1
  obtain ⟨m, d, b1, b2, b3, b4⟩ := h2
  refine ⟨n + m, n, fun i => if i ≤ n then c i else d (i - n), by omega, by simp [a1], by simp [a2], ?_, ?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm; simp only [Nat.add_zero, le_refl, if_true, Nat.zero_le]; rw [a1, a2, ← b1, b2]
    · beta_reduce; rw [if_neg (by omega), if_pos (Nat.zero_le _), show n + m - n = m by omega, b2, a1]
  · intro i hi
    by_cases h : i ≤ n
    · simp only [h, if_true]; exact a3 i h
    · simp only [h, if_false]; exact b3 _ (by omega)
  · intro i hi
    rcases lt_trichotomy i n with h | h | h
    · simp only [h.le, show i + 1 ≤ n from h, if_true]; exact a4 i h
    · subst h
      simp only [le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false, show i + 1 - i = 1 by omega]
      rw [a2, ← b1]; exact b4 0 (by omega)
    · simp only [show ¬ i ≤ n by omega, show ¬ i + 1 ≤ n by omega, if_false, show i + 1 - n = (i - n) + 1 by omega]
      exact b4 _ (by omega)

/-- **Directed network decomposition.** For every `k ≥ 2` there is a constant `C`: every digraph on `N` vertices has, for every `g ≥ C` with
`C * N ≤ g ^ k`, a colouring with `k` colours such that two vertices in the same strongly connected component of one colour class are joined
in `G` by walks of length at most `g`. -/
theorem netdecomp (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : V → V → Prop) (g : ℕ), C ≤ g →
    C * (Fintype.card V : ℝ) ≤ (g:ℝ)^k → ∃ col : V → Fin k, ∀ i u v, Reach G {w | col w = i} u v → Reach G {w | col w = i} v u → ∃ n ≤ g, Walk G n u v := by
  obtain ⟨ξ, H, K, C, hξ, hC, hcon⟩ := con_exists k hk
  refine ⟨C, hC, ?_⟩
  intro V _ G g hCg hNg
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    exact ⟨fun v => this.elim v, fun i u => this.elim u⟩
  have hN : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hV
  have S := hcon _ g hN hCg hNg
  have hw : 0 < 2 * w0 k := by unfold w0; positivity
  have hex : ∃ T : ℕ, (Fintype.card V : ℝ) < 2^(2 * w0 k * T) := by
    obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (Fintype.card V : ℝ) (by norm_num : (1:ℝ) < 2)
    exact ⟨T, hT.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ hw))⟩
  have hall : ∀ T : ℕ, (∀ i < T, (2:ℝ)^(2 * w0 k * i) ≤ Fintype.card V) → ∃ F β, Sta G k ξ K g T (∅ : Finset (Fin k)) F β := by
    intro T
    induction T with
    | zero => intro _; exact ⟨_, _, Sta.init S⟩
    | succ T ih =>
      intro h
      obtain ⟨F, β, s⟩ := ih fun i hi => h i (by omega)
      exact s.round S (by simp) hξ (h T (by omega))
  obtain ⟨F, β, s⟩ := hall (Nat.find hex) fun i hi => not_lt.mp (Nat.find_min hex hi)
  have hT := Nat.find_spec hex
  have hl : ∀ a, lev (Nat.find hex) (∅ : Finset (Fin k)) a = Nat.find hex := fun a => by simp [lev]
  have hem : ∀ a v, β a v = ∅ := by
    intro a v
    rcases s.small a with h0 | h0
    · exfalso
      rw [hl] at h0; rw [h0] at hT; simp at hT
      exact hV hT
    · have h1 := h0 v
      rw [hl] at h1
      have h2 : (Fintype.card V : ℝ) / 2^(2 * w0 k * Nat.find hex + 1) < 1 := by
        rw [div_lt_one (by positivity), pow_succ]; linarith
      have h3 : ((β a v).card : ℝ) < 1 := h1.trans_lt h2
      have h4 : (β a v).card < 1 := by exact_mod_cast h3
      exact card_eq_zero.mp (by omega)
  have hcov : ∀ v, ∃ a, v ∉ F a := by
    intro v; by_contra h
    have : v ∈ FB F univ := mem_FB.mpr fun b _ => by by_contra h'; exact h ⟨b, h'⟩
    rw [s.emp] at this; exact notMem_empty _ this
  choose col hcol using hcov
  refine ⟨col, fun i u v h1 h2 => ?_⟩
  obtain ⟨n, m, c, hmn, c0, cm, cn, hc, ha⟩ := closed h1 h2
  obtain ⟨S', hS, hin⟩ := walk_leaf (s.spl i) n c (fun j hj => mem_sdiff.mpr ⟨mem_univ _, by
    have : col (c j) = i := hc j hj
    rw [← this]; exact hcol _⟩) ha cn
  rcases hS with hS | ⟨t, hS⟩
  · have := hS _ (hin 0 (Nat.zero_le _)) _ (hin m hmn)
    rwa [c0, cm] at this
  · have := hS _ (hin 0 (Nat.zero_le _)) (self_mem (hin 0 (Nat.zero_le _)))
    rw [hem] at this; exact absurd this (notMem_empty _)

end Decomp
