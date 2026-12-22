import Attractor.Chain
import Attractor.CenterCharge
import Attractor.Choice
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

def width (n : ℕ) := ⌊Real.logb 2 ((n:ℝ)+2)⌋₊ + 1
lemma width_le (n : ℕ) : (width n : ℝ) ≤ 2 * Real.logb 2 (n+2) := by
  have h := log_one n
  unfold width
  push_cast
  linarith only [Nat.floor_le (zero_le_one.trans h),h]
lemma capacity (n : ℕ) : n+1 ≤ 2^width n := by
  have e : Real.logb 2 ((n:ℝ)+2) < width n := by
    unfold width
    push_cast
    exact Nat.lt_floor_add_one _
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity),Real.rpow_natCast] at e
  exact_mod_cast (show (n:ℝ)+1 ≤ 2^width n by linarith)

lemma fixed (β : Type) [Fintype β] (b : ℕ) (h : Fintype.card β ≤ 2^b) :
    ∃ f : β → List Bool, Function.Injective f ∧ ∀ x, (f x).length = b := by
  have c : Fintype.card β ≤ Fintype.card (Fin b → Bool) := by
    simpa [Fintype.card_fun] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  exact ⟨fun x => List.ofFn (f x),fun x y e => f.injective (List.ofFn_injective e),fun _ => by simp⟩

def send {β : Type} (f : β → List Bool) : List β → List Bool
  | [] => [false]
  | x :: xs => true :: (f x ++ send f xs)
lemma send_len {β : Type} {f : β → List Bool} (h : ∀ x, (f x).length = k) (xs : List β) :
    (send f xs).length = xs.length*(k+1)+1 := by
  induction xs with
  | nil => simp [send]
  | cons x xs ih => simp only [send,List.length_cons,List.length_append,h,ih]; ring
lemma send_parse {β : Type} {f : β → List Bool} (inj : Function.Injective f)
    (h : ∀ x, (f x).length = k) (xs ys : List β) (s t : List Bool)
    (e : send f xs ++ s = send f ys ++ t) : xs = ys ∧ s = t := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [send] at e ⊢; exact e
  | cons x xs ih =>
    cases ys with
    | nil => simp [send] at e
    | cons y ys =>
      simp only [send,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at e
      obtain ⟨a,b⟩ := List.append_inj e (by rw [h,h])
      obtain ⟨rfl,rfl⟩ := ih ys b
      rw [inj a]; exact ⟨rfl,rfl⟩

def initial (T : ℤ → α) := (univ : Finset (Fin 24 → α)).filter fun w => List.ofFn w ∈ spec T
lemma initial_eq (T : ℤ → α) : (initial T).image List.ofFn = spec T := by
  ext w
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hf).2
  intro h
  obtain ⟨f,hf,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,h⟩,rfl⟩
lemma initial_card (M : Marked n T P μ) : ((initial T).card : ℝ) ≤ 24 * mass P μ := by
  rw [← card_image_of_injective _ List.ofFn_injective,initial_eq]
  exact spec_size M

lemma header (n : ℕ) :
    ∃ f : (ℤ → Letter n) → List Bool,
      (∀ T T' s s', f T ++ s = f T' ++ s' → S T 24 = S T' 24 ∧ s = s') ∧
      ∀ T P μ, Marked n T P μ → ((f T).length : ℝ) ≤ 1200 * mass P μ * Real.logb 2 (n+2) := by
  have c : Fintype.card (Fin 24 → Letter n) ≤ 2^(width n * 24) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (capacity n) _
  obtain ⟨g,inj,l⟩ := fixed _ _ c
  refine ⟨fun T => send g (initial T).toList,?_,?_⟩
  · intro T T' s s' e
    obtain ⟨a,b⟩ := send_parse inj l _ _ _ _ e
    have h : initial T = initial T' := by simpa using congrArg List.toFinset a
    rw [← spec_eq,← spec_eq,← initial_eq,← initial_eq,h]
    exact ⟨rfl,b⟩
  intro T P μ M
  rw [send_len l,length_toList]
  push_cast
  have w := width_le n
  have r := log_one n
  have mg := (mass_pos M).2
  have z : 1 ≤ mass P μ * Real.logb 2 (n+2) := one_le_mul_of_one_le_of_one_le mg r
  have b : (width n:ℝ)*24+1 ≤ 49 * Real.logb 2 (n+2) := by linarith
  have h := mul_le_mul (initial_card M) b (by positivity) (by linarith)
  linarith only [h,z]

def count (n : ℕ) := (n+1)^2
lemma many (n : ℕ) : Fintype.card (Text n) < 2^count n := by
  rw [Fintype.card_fun,Fintype.card_fin]
  have e : n ≤ 2^n := Nat.lt_two_pow_self.le
  refine (Nat.pow_le_pow_left e n).trans_lt ?_
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by norm_num) (by unfold count; nlinarith)

lemma tag (n : ℕ) : ∃ f : Fin (count n) → List Bool, Function.Injective f ∧
    ∀ i, (f i).length = width n * 2 := by
  apply fixed
  rw [Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left (capacity n) _

lemma choose_orders {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Text n → List Bool) (D : ℝ)
    (h : ∀ s g, IsFractional s g →
      ∑ ω, ((f ω s).length : ℝ) ≤ D * (∑ p, g p) * Real.logb 2 (n+2) * Fintype.card Ω) :
    ∃ (a : Fin (count n) → Ω) (idx : Text n → Fin (count n)),
      ∀ s g, IsFractional s g → ((f (a (idx s)) s).length : ℝ) ≤
        2 * (D * (∑ p, g p) * Real.logb 2 (n+2)) := by
  let Bad (s : Text n) (ω : Ω) := ∃ g, IsFractional s g ∧
    2 * (D * (∑ p, g p) * Real.logb 2 (n+2)) < ((f ω s).length : ℝ)
  have half (s : Text n) : 2 * (univ.filter (Bad s)).card ≤ Fintype.card Ω := by
    rcases (univ.filter (Bad s)).eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨ω,hω,minimal⟩ := exists_min_image _ (fun ω => ((f ω s).length : ℝ)) ne
    obtain ⟨g,hg,b⟩ := (mem_filter.mp hω).2
    have mk := markov_half (fun ω => ((f ω s).length : ℝ)) (fun _ => Nat.cast_nonneg _) _ (h s g hg)
    exact (Nat.mul_le_mul_left 2 (card_le_card (fun w hw =>
      mem_filter.mpr ⟨mem_univ _,b.trans_le (minimal w hw)⟩))).trans mk
  obtain ⟨a,ha⟩ := good_list Bad half _ (many n)
  choose idx hi using ha
  exact ⟨a,idx,fun s g hg => le_of_not_gt fun b => hi s ⟨g,hg,b⟩⟩
end Attractor.CC
