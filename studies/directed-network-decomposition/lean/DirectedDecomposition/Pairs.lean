import DirectedDecomposition.Tools

/-! Pair counts, intersections F_B, numerical conditions of a step. -/

open Finset
open scoped Classical
set_option linter.all false
namespace Decomp

variable {V : Type*} [Fintype V]

/-! ### many linear and quadratic costs at once -/
section multi
variable {Ξ : Type*} [Fintype Ξ] {bd : Ξ → ℝ} {us : Ξ → V → ℝ} {ps : Ξ → V → V → ℝ} {ks : Ξ → V → ℝ}

lemma T_multi (X Z : Finset V) : T (fun x y => ∑ ξ, ps ξ x y / bd ξ) X Z = ∑ ξ, T (ps ξ) X Z / bd ξ := by
  unfold T
  have h1 : ∀ x ∈ X, ∑ y ∈ Z, ∑ ξ, ps ξ x y / bd ξ = ∑ ξ, (∑ y ∈ Z, ps ξ x y) / bd ξ := fun x _ => by
    rw [sum_comm]; exact sum_congr rfl fun ξ _ => (sum_div _ _ _).symm
  rw [sum_congr rfl h1, sum_comm]
  exact sum_congr rfl fun ξ _ => (sum_div _ _ _).symm

lemma Phi_multi (D : Finset V) : Phi (fun x y => ∑ ξ, ps ξ x y / bd ξ) (fun y => ∑ ξ, us ξ y / bd ξ) D = ∑ ξ, Phi (ps ξ) (us ξ) D / bd ξ := by
  unfold Phi
  rw [T_multi, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun ξ _ => ?_
  rw [add_div, sum_div]

lemma Psi_multi (a : ℝ) (R : Finset V) : Psi (fun x y => ∑ ξ, ps ξ x y / bd ξ) (fun y => ∑ ξ, ks ξ y / bd ξ) a (fun y => ∑ ξ, us ξ y / bd ξ) R
    = ∑ ξ, Psi (ps ξ) (ks ξ) a (us ξ) R / bd ξ := by
  unfold Psi
  simp only [T_sy]
  rw [T_multi]
  have : ∀ y, ∑ ξ, us ξ y / bd ξ + ∑ ξ, ks ξ y / bd ξ = ∑ ξ, (us ξ y + ks ξ y) / bd ξ := fun y => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun ξ _ => by rw [add_div]
  simp only [this]
  rw [sum_comm, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ξ _ => ?_
  rw [← sum_div]; ring

lemma Phi_nonneg {p : V → V → ℝ} {u : V → ℝ} (hp : ∀ x y, 0 ≤ p x y) (hu : ∀ y, 0 ≤ u y) (D : Finset V) : 0 ≤ Phi p u D :=
  add_nonneg (sum_nonneg fun y _ => hu y) (T_nonneg hp)
end multi

/-! ### pairs -/
/-- number of pairs `(z, y)` with `z ∈ X`, `y ∈ Z`, `y ∈ β z` -/
noncomputable def pr (β : V → Finset V) (X Z : Finset V) : ℝ := ∑ z ∈ X, ((Z ∩ β z).card : ℝ)

variable {β : V → Finset V} {X X' Z Z' : Finset V}

lemma pr_nonneg : 0 ≤ pr β X Z := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma pr_mono (h1 : X ⊆ X') (h2 : Z ⊆ Z') : pr β X Z ≤ pr β X' Z' := by
  unfold pr
  calc _ ≤ ∑ z ∈ X, ((Z' ∩ β z).card : ℝ) := sum_le_sum fun z _ => by exact_mod_cast card_le_card (inter_subset_inter_right h2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => Nat.cast_nonneg _

lemma pr_unionl : pr β (X ∪ X') Z ≤ pr β X Z + pr β X' Z := by
  unfold pr
  rw [← sum_union_inter]
  linarith [sum_nonneg fun z (_ : z ∈ X ∩ X') => (Nat.cast_nonneg ((Z ∩ β z).card) : (0:ℝ) ≤ _)]

lemma pr_unionr : pr β X (Z ∪ Z') ≤ pr β X Z + pr β X Z' := by
  unfold pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [union_inter_distrib_right]; exact_mod_cast card_union_le _ _

lemma pr_le_mul : pr β X Z ≤ X.card * Z.card := by
  unfold pr
  calc _ ≤ ∑ z ∈ X, (Z.card : ℝ) := sum_le_sum fun z _ => by exact_mod_cast card_le_card inter_subset_left
    _ = _ := by simp

lemma pr_le_of {m : ℝ} (h : ∀ z, ((Z ∩ β z).card : ℝ) ≤ m) : pr β X Z ≤ X.card * m := by
  unfold pr
  calc _ ≤ ∑ z ∈ X, m := sum_le_sum fun z _ => h z
    _ = _ := by simp

lemma pr_markov {m : ℝ} : ((X.filter fun z => m < ((Z ∩ β z).card : ℝ)).card : ℝ) * m ≤ pr β X Z := by
  unfold pr
  calc _ = ∑ z ∈ X.filter fun z => m < ((Z ∩ β z).card : ℝ), m := by simp
    _ ≤ ∑ z ∈ X.filter fun z => m < ((Z ∩ β z).card : ℝ), ((Z ∩ β z).card : ℝ) := sum_le_sum fun z hz => (mem_filter.mp hz).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _

lemma pr_eq : pr β X Z = ∑ z ∈ X, ∑ y ∈ Z, if y ∈ β z then (1:ℝ) else 0 := sum_congr rfl fun z _ => (sum_ind Z (β z)).symm

/-! ### colours -/
variable {ι : Type*} [Fintype ι]

/-- vertices that lie in all `F b`, `b ∈ B` -/
noncomputable def FB (F : ι → Finset V) (B : Finset ι) : Finset V := univ.filter fun v => ∀ b ∈ B, v ∈ F b

lemma mem_FB {F : ι → Finset V} {B : Finset ι} {v : V} : v ∈ FB F B ↔ ∀ b ∈ B, v ∈ F b := by simp [FB]

lemma FB_congr {F F' : ι → Finset V} {B : Finset ι} (h : ∀ b ∈ B, F b = F' b) : FB F B = FB F' B := by
  ext v; rw [mem_FB, mem_FB]; exact forall₂_congr fun b hb => by rw [h b hb]

/-- leaf of one type with named balls -/
def HL (G : V → V → Prop) (g : ℕ) (β : V → Finset V) (b : ℕ) (S : Finset V) : Prop :=
  Tight G g S ∨ ∃ t, ∀ v ∈ S, ball G t S v b ⊆ β v

lemma Split.nameH {I : Type*} [Fintype I] {d : Dat V I} (h1 : ∀ i, 0 ≤ d.M' i) (h2 : 0 ≤ d.θ') {R D : Finset V} (h : Split d.G d.Leaf R D) :
    ∃ β : V → Finset V, (∀ v, d.Small (β v)) ∧ Split d.G (HL d.G d.g β d.b') R D := by
  have he : d.Small (∅ : Finset V) := ⟨by simpa using h1, by simpa using h2⟩
  induction h with
  | done R hR =>
    rcases hR with hA | ⟨t, hB⟩
    · exact ⟨fun _ => ∅, fun _ => he, Split.done R (Or.inl hA)⟩
    · refine ⟨fun v => if v ∈ R then ball d.G t R v d.b' else ∅, ?_, Split.done R (Or.inr ⟨t, ?_⟩)⟩
      · intro v; by_cases hv : v ∈ R
        · simpa [hv] using hB v hv
        · simpa [hv] using he
      · intro v hv; simp [hv]
  | cut t Q L R₂ D₁ D₂ q1 q2 q3 q4 _ _ i1 i2 =>
    obtain ⟨β1, hs1, hd1⟩ := i1
    obtain ⟨β2, hs2, hd2⟩ := i2
    refine ⟨fun v => if v ∈ Q then β1 v else β2 v, ?_, ?_⟩
    · intro v; by_cases hv : v ∈ Q
      · simpa [hv] using hs1 v
      · simpa [hv] using hs2 v
    · refine Split.cut t Q L R₂ D₁ D₂ q1 q2 q3 q4 (hd1.imp ?_) (hd2.imp ?_)
      · rintro S hS (h | ⟨t, h⟩)
        · exact Or.inl h
        · refine Or.inr ⟨t, fun v hv => ?_⟩
          simpa [hS hv] using h v hv
      · rintro S hS (h | ⟨t, h⟩)
        · exact Or.inl h
        · refine Or.inr ⟨t, fun v hv => ?_⟩
          have : v ∉ Q := fun hq => disjoint_left.mp q2 hq (hS hv)
          simpa [this] using h v hv

/-- numerical conditions for one step; `k` colours, sizes indexed by the number of colours in `B` -/
structure NumK (k g n b b' rs h : ℕ) (Xc lam τ J : ℝ) (sz sz' Mb M' ms ki ks bs es : ℕ → ℝ) (pbc : ℕ → ℕ → ℝ) : Prop where
  hk : 2 ≤ k
  hXc : 0 < Xc
  hki : ∀ j, 0 < ki j
  hks : ∀ j, 0 < ks j
  hM' : ∀ j, 0 < M' j
  hms : ∀ j, 0 < ms j
  hMb : ∀ j, 0 < Mb j
  hsz : ∀ j, 0 ≤ sz j
  hbs : ∀ j, 0 < bs j
  hes : ∀ j, 0 ≤ es j
  hmM : ∀ j, ms j ≤ M' j
  hn : 0 < n
  hMn : M' (k-1) ≤ n
  hMbn : Mb (k-1) ≤ n
  hb : b' + 12 * n ≤ b
  hb2 : 2 * n < b - 8 * n
  hrs : b ≤ rs
  hJ : 0 < J
  hsJ : sz (k-1) ≤ n * J
  hlam : 0 ≤ lam
  hτ : 0 < τ
  hτ1 : τ ≤ 1
  hpow : 1 + τ < τ * (1 + lam)^n
  hrad : 4 * rs + 24 * n + 1 < g
  w1 : ∀ j, Xc * Mb j ≤ n * ki j
  w2 : ∀ j, Xc * ms j ≤ n * ks j
  v1 : ∀ j, Xc * sz j ≤ 2^h * M' j
  v2 : ∀ j, Xc * sz j * τ ≤ ms j
  v3 : (2:ℝ)^h * τ ≤ 1
  cr : ∀ j₁ j₂, Xc * pbc j₁ j₂ ≤ Mb j₁ * Mb j₂
  e1 : ∀ j, (4 * h + 1) * J * 2^h * ks j ≤ es j
  s1 : ∀ j, ((8 * h + 10) * lam) * sz j ≤ bs j / Xc
  s2 : ∀ j, sz j ≤ sz' j
  s3 : ∀ j, sz (j+1) + bs j + es j ≤ sz' (j+1)

end Decomp
