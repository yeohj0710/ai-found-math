import Attractor.CenterLevel
open Finset Classical
noncomputable section
namespace Attractor.CC

variable {α : Type} [LinearOrder α] [Fintype α] [Zero α]
variable {T : ℤ → α} {K n u m k i j : ℕ} {σ : Equiv.Perm (Key K α)}
variable {a b p t : ℤ} {d : Bool} {P : Finset ℤ} {μ : ℤ → ℝ}
set_option maxHeartbeats 1600000
variable {U L : List α} {l : ℕ}
variable {x : Cell α}
variable {v : Dir}

lemma charges (M : Marked n T P μ) (σ : Orders K α) (hK : 4*2^i ≤ K)
    (h : 24*2^i ≤ m) (h' : m ≤ 42*2^i) (j : ℕ) :
    ∃ (F : Finset (Pair α)) (l : Pair α → ℝ),
      (∀ z ∈ F, z.2 ∈ P ∧ 0 ≤ l z ∧ l z ≤ μ z.2 ∧ Nonempty (Wit σ T (2^i) m (2^j) z.1 z.2)) ∧
      (∀ c, ∑ z ∈ F.filter (fun z => z.1 = c), l z ≤ 1) ∧
      (∑ z ∈ F, l z) = ((crit σ T (2^i) m (2^j)).card : ℝ) := by
  let D := crit σ T (2^i) m (2^j)
  let R (c : Cell α) (p : ℤ) := Nonempty (Wit σ T (2^i) m (2^j) c p)
  let F := (D ×ˢ P).filter fun z => R z.1 z.2
  let tot (c : Cell α) := ∑ z ∈ F.filter (fun z => z.1 = c), μ z.2
  have large (c : Cell α) (hc : c ∈ D) : 1 ≤ tot c := by
    have eq : F.filter (fun z => z.1 = c) = (P.filter (R c)).image (Prod.mk c) := by
      ext ⟨y,p⟩
      simp only [F,mem_filter,mem_product,mem_image,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_,hp⟩,hr⟩,rfl⟩
        exact ⟨p,⟨hp,hr⟩,rfl,rfl⟩
      · rintro ⟨q,⟨hq,hr⟩,rfl,rfl⟩
        exact ⟨⟨⟨hc,hq⟩,hr⟩,rfl⟩
    unfold tot
    rw [eq,sum_image (by intro p _ q _ e; exact congrArg Prod.snd e)]
    exact witness_mass M (by positivity) hK h h' (by positivity) hc
  let l (z : Pair α) := μ z.2 / tot z.1
  have hc (z : Pair α) (hz : z ∈ F) := (mem_product.mp (mem_filter.mp hz).1)
  have unit (c : Cell α) (h : c ∈ D) :
      ∑ z ∈ F.filter (fun z => z.1 = c), l z = 1 := by
    have hpos : 0 < tot c := lt_of_lt_of_le zero_lt_one (large _ h)
    calc
      _ = ∑ z ∈ F.filter (fun z => z.1 = c), μ z.2 / tot c := by
        apply sum_congr rfl
        intro z hz
        unfold l
        rw [(mem_filter.mp hz).2]
      _ = 1 := by rw [← sum_div]; exact div_self hpos.ne'
  refine ⟨F,l,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hd,hp⟩ := hc z hz
    have e := large _ hd
    have pos := M.pos _ hp
    exact ⟨hp,div_nonneg pos.le (by linarith),div_le_self pos.le e,(mem_filter.mp hz).2⟩
  · intro c
    by_cases h : c ∈ D
    · exact (unit c h).le
    have e : F.filter (fun z => z.1 = c) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hz',eq⟩ := mem_filter.mp hz
      exact h (eq ▸ (hc z hz').1)
    simp [e]
  · rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) (fun z hz => (hc z hz).1) l,
        sum_congr rfl unit]
    simp [D]


def falls (H : Pot n T P μ v) (i j : ℕ) (p : ℤ) :=
  Q j * H.Z (i+7) p < H.Z i p

def fee (P : Finset ℤ) (μ : ℤ → ℝ) (r : ℤ → Prop) := ∑ p ∈ P.filter r, μ p

lemma fee_sum {β : Type} (F : Finset β) (R : β → ℤ → Prop) (P : Finset ℤ) (μ : ℤ → ℝ) :
    ∑ z ∈ F, fee P μ (R z) =
      ∑ p ∈ P, μ p * ((F.filter fun z => R z p).card : ℝ) := by
  unfold fee
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

def dropLog (H : Pot n T P μ v) (i : ℕ) (p : ℤ) :=
  max 0 (Real.logb 2 (H.Z i p / H.Z (i+7) p))

lemma falls_count (H : Pot n T P μ v) (hp : p ∈ P) (i B : ℕ) :
    (((range B).filter (fun j => falls H i j p)).card : ℝ) ≤ 1 + 3 * dropLog H i p := by
  let J := (range B).filter (fun j => falls H i j p)
  have h : ((J.erase 0).card : ℝ) ≤ 3 * dropLog H i p := by
    apply level_count (H.pos i p hp) (H.pos (i+7) p hp)
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    exact ⟨by omega,(mem_filter.mp hj).2⟩
  have le : J.card ≤ 1+(J.erase 0).card := by
    by_cases z : 0 ∈ J
    · rw [card_erase_of_mem z]; omega
    · rw [erase_eq_of_notMem z]; omega
  exact le_trans (by exact_mod_cast le : (J.card : ℝ) ≤ 1+((J.erase 0).card : ℝ))
    (add_le_add_right h _)

lemma falls_sum (M : Marked n T P μ) (H : Pot n T P μ v) (B i : ℕ) : ∑ j ∈ range B, fee P μ (falls H i j) ≤
      mass P μ + 3 * ∑ p ∈ P, μ p * dropLog H i p := by
    rw [fee_sum]
    calc
      _ ≤ ∑ p ∈ P, μ p * (1+3*dropLog H i p) := sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (falls_count H hp i B) (M.pos p hp).le
      _ = _ := by
        rw [mass,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun p _ => by ring

lemma log_one (n : ℕ) : 1 ≤ Real.logb 2 ((n:ℝ)+2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one]
  exact le_add_of_nonneg_left (by positivity)


def loss (B : Pot n T P μ v) (σ : Orders K α) (i j : ℕ) :=
  9 * ∑ p ∈ P.filter (falls B i j), μ p * (pool σ T (2^i) (p-128*((2^i:ℕ):ℤ))).card

lemma per_level (M : Marked n T P μ) (B : ∀ d, Pot n T P μ d)
    (σ : Orders K α) (hK : 4*2^i ≤ K) (h : 24*2^i ≤ m) (h' : m ≤ 42*2^i) (j : ℕ) :
    ((crit σ T (2^i) m (2^j)).card : ℝ) ≤
      ∑ v, (budget (B v) σ i * decay j + loss (B v) σ i j) := by
  obtain ⟨F,l,H,cell,tot⟩ := charges M σ hK h h' j
  let W (z : F) := Classical.choice (H _ z.2).2.2.2
  let R (v : Dir) (z : Pair α) := ∃ w : Wit σ T (2^i) m (2^j) z.1 z.2, w.v = v
  have nn : ∀ z ∈ F, 0 ≤ l z := fun z hz => (H z hz).2.1
  rw [← tot]
  have cover : ∑ z ∈ F, l z ≤ ∑ v, ∑ z ∈ F.filter (R v), l z := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro z hz
    obtain ⟨w⟩ := (H z hz).2.2.2
    have e : R w.v z := ⟨w,rfl⟩
    exact (ite_eq_left e : (if R w.v z then l z else 0) = l z).ge.trans
      (single_le_sum (f:=fun v => if R v z then l z else 0)
        (fun v _ => by split; exact nn z hz; exact le_rfl) (mem_univ _))
  apply cover.trans
  apply sum_le_sum
  intro v _
  let G := F.filter (R v)
  let A (z : Pair α) := (B v).Z i z.2 ≤ Q j * (B v).Z (i+7) z.2
  rw [← sum_filter_add_sum_filter_not G A]
  apply add_le_add
  · let D := G.filter A
    have ex (z : D) := (mem_filter.mp (mem_filter.mp z.2).1).2
    choose w hw using ex
    have sub : D ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    apply level M (B v) hK (by omega) h' D l w
    · intro z
      have q := H _ (sub z.2)
      exact ⟨q.1,q.2.2.1,hw z⟩
    · exact fun z hz => nn z (sub hz)
    · intro c
      exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
        (fun z hz _ => nn z (mem_filter.mp hz).1)) (cell c)
    · exact fun z hz => (mem_filter.mp hz).2
  · let D := G.filter fun z => ¬ A z
    have sub : D ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    let w (z : D) := W ⟨z,sub z.2⟩
    have maps (z : D) (_ : z ∈ (univ : Finset D)) : z.val.2 ∈ P.filter (falls (B v) i j) :=
      mem_filter.mpr ⟨(H _ (sub z.2)).1,lt_of_not_ge (mem_filter.mp z.2).2⟩
    change ∑ z ∈ D, l z ≤ _
    rw [← sum_coe_sort D,← sum_fiberwise_of_maps_to (g:=fun z : D => z.val.2) maps,loss,mul_sum]
    apply sum_le_sum
    intro p hp
    let E := (univ : Finset D).filter fun z => z.val.2 = p
    have card : E.card ≤ 9 * (pool σ T (2^i) (p-128*((2^i:ℕ):ℤ))).card := by
      refine (reuse w E p (fun z hz => (mem_filter.mp hz).2)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      rw [← (mem_filter.mp hz).2]
      exact mem_filter.mpr ⟨(w z).loc,(w z).cen⟩
    calc
      _ ≤ ∑ _z ∈ E, μ p := sum_le_sum fun z hz =>
        (H _ (sub z.2)).2.2.1.trans_eq (congrArg μ (mem_filter.mp hz).2)
      _ = E.card * μ p := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (9*(pool σ T (2^i) (p-128*((2^i:ℕ):ℤ))).card:ℝ) * μ p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card) (M.pos p (mem_filter.mp hp).1).le
      _ = _ := by ring

lemma weighted (T : ℤ → α) (hu : 0 < u) (hK : 4*u ≤ K) (F : Finset ℤ) (g : ℤ → ℝ)
    (loc : ℤ → ℤ) (nn : ∀ p ∈ F, 0 ≤ g p) :
    ∑ σ : Orders K α, ∑ p ∈ F, g p * (pool σ T u (loc p)).card ≤
      40000 * (∑ p ∈ F, g p) * Fintype.card (Orders K α) := by
  rw [sum_comm,mul_sum,sum_mul]
  apply sum_le_sum
  intro p hp
  rw [← mul_sum,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (density T hu hK _) (nn _ hp)

def dropCost (B : Pot n T P μ v) (i : ℕ) := ∑ p ∈ P, μ p * dropLog B i p
lemma avg_dir (M : Marked n T P μ) (B : Pot n T P μ v) (hK : 4*2^i ≤ K) (N : ℕ) :
    ∑ σ : Orders K α, ∑ j ∈ range N, (budget B σ i * decay j + loss B σ i j) ≤
      (50000000000 * mass P μ + 1100000 * dropCost B i) * Fintype.card (Orders K α) := by
  have hu : 0 < (2:ℕ)^i := by positivity
  have J := weighted T hu hK (B.J (i+7)) (B.wt (i+7)) id (fun p _ => B.nn _ _)
  rw [B.total] at J
  have C := weighted T hu hK P μ (fun p => p-128*((2^i:ℕ):ℤ)) (fun p hp => (M.pos p hp).le)
  let R := (Fintype.card (Orders K α):ℝ)
  have b : ∑ σ : Orders K α, budget B σ i ≤ 9100000000 * mass P μ * R := by
    unfold budget
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    change ∑ σ : Orders K α, loadJ B σ i ≤ 40000 * mass P μ * R at J
    change ∑ σ : Orders K α, loadC σ T (2^i) P μ ≤ 40000 * mass P μ * R at C
    have g := (mass_pos M).2
    have r : 0 ≤ R := Nat.cast_nonneg _
    linarith only [J,C,mul_nonneg (zero_le_one.trans g) r]
  have lost : ∑ j ∈ range N, ∑ σ : Orders K α, loss B σ i j ≤
      360000 * (mass P μ + 3 * dropCost B i) * R := by
    calc
      _ ≤ ∑ j ∈ range N, 360000 * fee P μ (falls B i j) * R := by
        apply sum_le_sum
        intro j _
        unfold loss
        rw [← mul_sum]
        have q := weighted T hu hK (P.filter (falls B i j)) μ (fun p => p-128*((2^i:ℕ):ℤ))
          (fun p hp => (M.pos p (mem_filter.mp hp).1).le)
        unfold fee R
        linarith only [q]
      _ ≤ _ := by
        rw [← sum_mul,← mul_sum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (falls_sum M B N i) (by norm_num)) (Nat.cast_nonneg _)
  have r : 0 ≤ R := Nat.cast_nonneg _
  have g := mul_nonneg (zero_le_one.trans (mass_pos M).2) r
  have z : 0 ≤ dropCost B i := sum_nonneg fun p hp => mul_nonneg (M.pos _ hp).le (le_max_left _ _)
  have dec : ∑ j ∈ range N, decay j ≤ 5 := level_sum N
  have pos : 0 ≤ ∑ j ∈ range N, decay j := sum_nonneg fun _ _ => by unfold decay; positivity
  rw [sum_comm]
  simp only [sum_add_distrib,← sum_mul,← mul_sum]
  change _ ≤ _ * R
  linarith only [lost,mul_le_mul_of_nonneg_right b pos,mul_le_mul_of_nonneg_left dec g,g,mul_nonneg z r]
end Attractor.CC
