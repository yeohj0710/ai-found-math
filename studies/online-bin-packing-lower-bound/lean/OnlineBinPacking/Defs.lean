import Mathlib

/-! Online algorithms, loads, costs, offline packings. -/

open Finset
set_option linter.all false
namespace OnlineBinPacking
/-- A deterministic online algorithm: for the sizes seen so far, the last one being the current item, it names the bin of the current item. -/
abbrev Alg := List ℝ → ℕ

/-- the items `S`, arriving after the items `P`, with their bins -/
def place (A : Alg) : List ℝ → List ℝ → List (ℕ × ℝ)
  | _, [] => []
  | P, x :: S => (A (P ++ [x]), x) :: place A (P ++ [x]) S
/-- all items with their bins -/
def run (A : Alg) (l : List ℝ) : List (ℕ × ℝ) := place A [] l
/-- total size in bin `b` -/
noncomputable def load (b : ℕ) : List (ℕ × ℝ) → ℝ
  | [] => 0
  | p :: L => (if p.1 = b then p.2 else 0) + load b L
/-- the bins in use -/
def used (L : List (ℕ × ℝ)) : Finset ℕ := (L.map Prod.fst).toFinset
/-- the number of bins the algorithm uses -/
def cost (A : Alg) (l : List ℝ) : ℕ := (used (run A l)).card
/-- item sizes are in `(0, 1]` -/
def Sizes (l : List ℝ) : Prop := ∀ x ∈ l, 0 < x ∧ x ≤ 1
/-- the algorithm never overfills a bin -/
def Valid (A : Alg) : Prop := ∀ l, Sizes l → ∀ b, load b (run A l) ≤ 1
/-- the items can be split into `m` groups of total size at most one -/
def Fits (s : Multiset ℝ) (m : ℕ) : Prop := ∃ L : Multiset (Multiset ℝ), L.card = m ∧ L.join = s ∧ ∀ t ∈ L, t.sum ≤ 1
/-- the smallest number of bins, with all items known in advance -/
noncomputable def OPT (l : List ℝ) : ℕ := sInf {m | Fits (l : Multiset ℝ) m}

def cnt (b : ℕ) : List (ℕ × ℝ) → ℕ
  | [] => 0
  | p :: L => (if p.1 = b then 1 else 0) + cnt b L

variable {A : Alg}
lemma place_append : ∀ (S P S' : List ℝ), place A P (S ++ S') = place A P S ++ place A (P ++ S) S'
  | [], P, S' => by simp [place]
  | x :: S, P, S' => by simp [place, place_append S (P ++ [x]) S']
lemma run_append (P S : List ℝ) : run A (P ++ S) = run A P ++ place A P S := by
  unfold run; rw [place_append]; simp
lemma load_append (b : ℕ) : ∀ L M : List (ℕ × ℝ), load b (L ++ M) = load b L + load b M
  | [], M => by simp [load]
  | p :: L, M => by simp only [List.cons_append, load, load_append b L M]; ring
lemma cnt_append (b : ℕ) : ∀ L M : List (ℕ × ℝ), cnt b (L ++ M) = cnt b L + cnt b M
  | [], M => by simp [cnt]
  | p :: L, M => by simp only [List.cons_append, cnt, cnt_append b L M]; ring
lemma used_append (L M : List (ℕ × ℝ)) : used (L ++ M) = used L ∪ used M := by simp [used, List.toFinset_append]
lemma used_cons (p : ℕ × ℝ) (L : List (ℕ × ℝ)) : used (p :: L) = insert p.1 (used L) := by simp [used]
lemma mem_used {b : ℕ} : ∀ {L : List (ℕ × ℝ)}, b ∈ used L ↔ 0 < cnt b L
  | [] => by simp [used, cnt]
  | p :: L => by
    rw [used_cons, mem_insert, mem_used, cnt]
    by_cases h : p.1 = b
    · simp [h]
    · simp [h, Ne.symm h]
lemma place_length : ∀ (S P : List ℝ), (place A P S).length = S.length
  | [], P => rfl
  | x :: S, P => by simp [place, place_length S]
lemma place_snd : ∀ (S P : List ℝ), ∀ p ∈ place A P S, p.2 ∈ S
  | [], P, p, h => by simp [place] at h
  | x :: S, P, p, h => by
    simp only [place, List.mem_cons] at h
    rcases h with h | h
    · rw [h]; simp
    · exact List.mem_cons_of_mem _ (place_snd S _ p h)
lemma load_ge {b : ℕ} {s : ℝ} : ∀ {L : List (ℕ × ℝ)}, (∀ p ∈ L, s ≤ p.2) → s * cnt b L ≤ load b L
  | [], h => by simp [cnt, load]
  | p :: L, h => by
    have ih := load_ge (b := b) fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    simp only [cnt, load]
    split_ifs <;> push_cast <;> linarith
lemma load_place {b : ℕ} {s : ℝ} {P S : List ℝ} (h : ∀ x ∈ S, s ≤ x) : s * cnt b (place A P S) ≤ load b (place A P S) :=
  load_ge fun p hp => h _ (place_snd _ _ p hp)
lemma sum_cnt {B : Finset ℕ} : ∀ {L : List (ℕ × ℝ)}, used L ⊆ B → ∑ b ∈ B, cnt b L = L.length
  | [], h => by simp [cnt]
  | p :: L, h => by
    rw [used_cons, insert_subset_iff] at h
    simp only [cnt, sum_add_distrib, sum_cnt h.2, List.length_cons, sum_ite_eq, h.1, if_true]; ring
lemma cost_eq {B : Finset ℕ} {l : List ℝ} (h : used (run A l) ⊆ B) : (cost A l : ℝ) = ∑ b ∈ B, if 0 < cnt b (run A l) then (1:ℝ) else 0 := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, cost]
  congr 2; ext b; rw [mem_filter, mem_used]
  exact ⟨fun hb => ⟨h (mem_used.2 hb), hb⟩, fun hb => hb.2⟩
lemma OPT_le {l : List ℝ} {m : ℕ} (h : Fits (l : Multiset ℝ) m) : OPT l ≤ m := Nat.sInf_le h

/-! offline packings -/
lemma Fits.add {s t : Multiset ℝ} {m n : ℕ} (h : Fits s m) (h' : Fits t n) : Fits (s + t) (m + n) := by
  obtain ⟨L, a, b, c⟩ := h
  obtain ⟨L', a', b', c'⟩ := h'
  refine ⟨L + L', by rw [Multiset.card_add, a, a'], by rw [Multiset.join_add, b, b'], ?_⟩
  intro t ht
  rcases Multiset.mem_add.1 ht with h | h
  · exact c t h
  · exact c' t h
lemma fits_one {t : Multiset ℝ} (h : t.sum ≤ 1) : Fits t 1 :=
  ⟨{t}, by simp, by simp, by simpa using h⟩
lemma fits_zero : Fits 0 0 := ⟨0, by simp, by simp, by simp⟩
lemma split_card : ∀ (k : ℕ) (S : Multiset ℝ), k ≤ S.card → ∃ S₁ S₂, S = S₁ + S₂ ∧ S₁.card = k := by
  intro k S h
  induction S using Quotient.inductionOn with
  | h l =>
    refine ⟨(l.take k : Multiset ℝ), (l.drop k : Multiset ℝ), ?_, ?_⟩
    · show (l : Multiset ℝ) = _; rw [Multiset.coe_add, List.take_append_drop]
    · simpa using h
/-- `m` bins, each with `k` of the items in `S` (all at most `α`) and the items in `t` -/
lemma fits_group {α : ℝ} {t : Multiset ℝ} {k : ℕ} (ht : k * α + t.sum ≤ 1) : ∀ (m : ℕ) (S : Multiset ℝ), S.card = k * m → (∀ a ∈ S, a ≤ α) → Fits (S + m • t) m
  | 0, S, h, _ => by
    have : S = 0 := by rw [← Multiset.card_eq_zero]; simpa using h
    rw [this, zero_smul, add_zero]; exact fits_zero
  | m+1, S, h, ha => by
    obtain ⟨S₁, S₂, e, c⟩ := split_card k S (by rw [h]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have c2 : S₂.card = k * m := by
      have := congrArg Multiset.card e; rw [Multiset.card_add, h, c] at this
      rw [Nat.mul_succ] at this; omega
    have f1 := fits_group ht m S₂ c2 fun a h' => ha a (by rw [e]; exact Multiset.mem_add.2 (Or.inr h'))
    have f2 : Fits (S₁ + t) 1 := by
      refine fits_one ?_
      rw [Multiset.sum_add]
      have := Multiset.sum_le_card_nsmul S₁ α fun a h' => ha a (by rw [e]; exact Multiset.mem_add.2 (Or.inl h'))
      rw [c, nsmul_eq_mul] at this; linarith
    have := f1.add f2
    rw [e, succ_nsmul]
    have e2 : S₁ + S₂ + (m • t + t) = S₂ + m • t + (S₁ + t) := by abel
    rw [e2]; exact this
end OnlineBinPacking
