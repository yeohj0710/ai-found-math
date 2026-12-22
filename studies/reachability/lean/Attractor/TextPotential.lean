import Mathlib
import Attractor.Potential
import Attractor.Telescoping
import Attractor.Words

/-!
# Lemmas 4.1 and 4.2 for an actual text

`T` is the padded text and `W i` is the set `S_(64 d)` for `d = 2^i`. A direction is given by an
offset `o d` and a length `k d`: the word `V(p,d)` is `T[p + o d, p + o d + k d)`.
-/

open Finset

namespace Attractor

/-- `V(p,d)`, given by its offset and length, is a substring of `J` -/
def Fac (T : ℤ → ℕ) (o : ℤ) (k : ℕ) {m : ℕ} (p : ℤ) (J : Fin m → ℕ) : Prop :=
  ∃ c : ℕ, c + k ≤ m ∧ ∀ i < k, ∀ h : c + i < m, J ⟨c + i, h⟩ = T (p + o + i)

/-- the three directions of the paper: forward, backward, centered -/
def IsDirection (o : ℕ → ℤ) (k : ℕ → ℕ) : Prop :=
  (∀ d, o d = 1 ∧ k d = d) ∨ (∀ d, o d = -d ∧ k d = d) ∨ (∀ d, o d = -d ∧ k d = 2 * d + 1)

theorem IsDirection.nested {o : ℕ → ℤ} {k : ℕ → ℕ} (h : IsDirection o k) {d D : ℕ} (hd : d ≤ D) :
    o D ≤ o d ∧ o d + k d ≤ o D + k D := by
  rcases h with h | h | h <;> obtain ⟨a, b⟩ := h d <;> obtain ⟨a', b'⟩ := h D <;> omega

theorem IsDirection.short {o : ℕ → ℤ} {k : ℕ → ℕ} (h : IsDirection o k) {d : ℕ} (hd : 1 ≤ d) :
    k d ≤ 3 * d ∧ -(d:ℤ) ≤ o d ∧ o d + k d ≤ d + 1 := by
  rcases h with h | h | h <;> obtain ⟨a, b⟩ := h d <;> omega

/-- every word `V(p,d)` lies in some word of length `64 d` -/
theorem fac_exists (T : ℤ → ℕ) (o : ℤ) (k m : ℕ) (hk : k ≤ m) (p : ℤ) :
    Fac T o k p (word T m (p + o)) :=
  ⟨0, by omega, fun i _ _ => by simp [word]⟩

/-- the start of the window that is used for a factor at offset `c` -/
def slot (d c : ℕ) : ℕ := min (c / (32 * d)) 254

theorem slot_spec {d c l : ℕ} (hd : 0 < d) (hl : l ≤ 3 * d) (hc : c + l ≤ 64 * (128 * d)) :
    slot d c * (32 * d) ≤ c ∧ c + l ≤ slot d c * (32 * d) + 64 * d := by
  have h1 := Nat.div_add_mod c (32 * d)
  have h2 := Nat.mod_lt c (show 0 < 32 * d by omega)
  unfold slot
  rcases le_total (c / (32 * d)) 254 with h | h
  · rw [min_eq_left h]
    rw [mul_comm] at h1
    constructor <;> omega
  · rw [min_eq_right h]
    have h3 : 254 * (32 * d) ≤ c / (32 * d) * (32 * d) := Nat.mul_le_mul_right _ h
    rw [mul_comm] at h1
    constructor <;> omega

open Classical in
/-- Lemmas 4.1 and 4.2 together, for the text `T`, the marked positions `P` and one direction.
There are potentials `Z i p` for the lengths `d = 2^i` with
(a) `μ p ≤ Z i p ≤ G`;
(b) the master inequality for every word of length `64 d` of the text;
(c) the telescoping bound for the ratios `Z(p, 2^i) / Z(p, 128 * 2^i)` over all scales. -/
theorem text_potential (T : ℤ → ℕ) (P : Finset ℤ) (hP : P.Nonempty) (μ : ℤ → ℝ)
    (hμ : ∀ p ∈ P, 0 < μ p) (W : (i : ℕ) → Finset (Fin (64 * 2 ^ i) → ℕ))
    (hW : ∀ i w, w ∈ W i ↔ ∃ a, word T (64 * 2 ^ i) a = w)
    (o : ℕ → ℤ) (k : ℕ → ℕ) (hdir : IsDirection o k) :
    ∃ Z : ℕ → ℤ → ℝ,
      (∀ i, ∀ p ∈ P, μ p ≤ Z i p ∧ Z i p ≤ ∑ q ∈ P, μ q) ∧
      (∀ i, ∀ J ∈ W i, ∑ p ∈ P.filter (fun p => Fac T (o (2 ^ i)) (k (2 ^ i)) p J),
        μ p / Z i p ≤ 1) ∧
      (∀ N : ℕ, ∑ i ∈ range N, ∑ p ∈ P, μ p * max 0 (Real.log (Z i p / Z (i + 7) p)) ≤
        (∑ q ∈ P, μ q) * (7 * Real.log P.card + 255 * N)) := by
  have : Nonempty P := hP.to_subtype
  let m : P → ℝ := fun p => μ p
  have hm : ∀ p, 0 < m p := fun p => hμ p p.2
  let R : (i : ℕ) → P → W i → Prop := fun i p J => Fac T (o (2 ^ i)) (k (2 ^ i)) (p : ℤ) J.1
  have hR : ∀ i p, ∃ J, R i p J := by
    intro i p
    have hs := (hdir.short (Nat.one_le_two_pow (n := i))).1
    exact ⟨⟨word T _ (p + o (2 ^ i)), (hW i _).2 ⟨_, rfl⟩⟩, fac_exists T _ _ _ (by omega) p⟩
  have hmas := fun i => master_inequality m hm (R i) (hR i)
  choose x hx0 hxsum hzpos hmaster hlow hup using hmas
  -- windows
  have hwin : ∀ i (J : W (i + 7)) (s : Fin 255),
      ∃ I : W i, ∀ t : ℕ, ∀ h : t < 64 * 2 ^ i, ∀ h' : (s:ℕ) * (32 * 2 ^ i) + t < 64 * 2 ^ (i + 7),
        I.1 ⟨t, h⟩ = J.1 ⟨s * (32 * 2 ^ i) + t, h'⟩ := by
    intro i J s
    obtain ⟨a, ha⟩ := (hW _ _).1 J.2
    refine ⟨⟨word T _ (a + (s * (32 * 2 ^ i) : ℕ)), (hW i _).2 ⟨_, rfl⟩⟩, fun t h h' => ?_⟩
    rw [← ha]
    simp only [word]
    congr 1
    push_cast
    ring
  choose win hwin using hwin
  have scale : ∀ i, ∑ p, m p * (z (R (i + 7)) (x (i + 7)) p / z (R i) (x i) p) ≤
      (255 : ℕ) * ∑ q, m q := by
    intro i
    rw [← hxsum (i + 7)]
    refine scale_change m hm (R i) (R (i + 7)) (x i) (x (i + 7)) (hx0 _) (hzpos i) (hmaster i)
      (win i) ?_
    rintro p J ⟨c, hc, hJ⟩
    have hd : 0 < 2 ^ i := by positivity
    have hD : 2 ^ (i + 7) = 128 * 2 ^ i := by ring
    obtain ⟨n1, n2⟩ := hdir.nested (show 2 ^ i ≤ 2 ^ (i + 7) by omega)
    have hs := (hdir.short (Nat.one_le_two_pow (n := i))).1
    -- position of the short factor inside `J`
    obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 n1)
    have hce : c + e + k (2 ^ i) ≤ 64 * (128 * 2 ^ i) := by rw [← hD]; omega
    obtain ⟨s1, s2⟩ := slot_spec hd hs hce
    have hslot : slot (2 ^ i) (c + e) < 255 := by
      unfold slot; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨⟨slot (2 ^ i) (c + e), hslot⟩, c + e - slot (2 ^ i) (c + e) * (32 * 2 ^ i), by omega, ?_⟩
    intro t ht h
    have hidx : slot (2 ^ i) (c + e) * (32 * 2 ^ i) +
        (c + e - slot (2 ^ i) (c + e) * (32 * 2 ^ i) + t) = c + (e + t) := by omega
    have hlt : c + (e + t) < 64 * 2 ^ (i + 7) := by omega
    rw [hwin i J _ _ h (by simp only [hidx]; exact hlt)]
    have h2 := hJ (e + t) (by omega) hlt
    simp only [hidx]
    rw [h2]
    congr 1
    push_cast
    linarith
  have tel := fun N => telescoping m hm (fun i p => z (R i) (x i) p) hlow hup 7 (255 : ℕ) scale N
  refine ⟨fun i p => if h : p ∈ P then z (R i) (x i) ⟨p, h⟩ else 0, ?_, ?_, ?_⟩
  · intro i p hp
    have hG : ∑ q ∈ P, μ q = ∑ q, m q := (sum_coe_sort P μ).symm
    simp only [hp, dite_true, hG]
    exact ⟨hlow i ⟨p, hp⟩, hup i ⟨p, hp⟩⟩
  · intro i J hJ
    refine le_trans (le_of_eq ?_) (hmaster i ⟨J, hJ⟩)
    rw [sum_filter, ← sum_coe_sort P]
    refine sum_congr rfl fun p _ => ?_
    simp [R, m]
  · intro N
    have hG : ∑ q ∈ P, μ q = ∑ q, m q := (sum_coe_sort P μ).symm
    rw [hG]
    refine le_trans (le_of_eq ?_) ((tel N).trans (le_of_eq ?_))
    · refine sum_congr rfl fun i _ => ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun p _ => by simp [m]
    · simp

end Attractor
