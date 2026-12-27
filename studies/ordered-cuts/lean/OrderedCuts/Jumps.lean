import OrderedCuts.Variation

/-! The deterministic count of output changes (Lemma 3). -/

open Finset
set_option linter.all false
namespace OrderedCuts
variable {d : ℕ} {F : (Fin d → ℕ) → ℕ} {T : ℕ → ℕ} {m : ℕ} {ω : Fin (2*d) → Fin 16}
/-- the last stage whose mark has index at most `j` -/
def ij (ω : Fin (2*d) → Fin 16) (j : ℕ) : ℕ := Nat.findGreatest (fun t => st ω t ≤ j) (2*d)
/-- later marks change the count at threshold `j` by this amount -/
def EE (F : (Fin d → ℕ) → ℕ) (T : ℕ → ℕ) (m : ℕ) (ω : Fin (2*d) → Fin 16) (j : ℕ) : ℕ := W F T ω m (2*d) j - W F T ω m (ij ω j) j
def SS (F : (Fin d → ℕ) → ℕ) (T : ℕ → ℕ) (m : ℕ) (ω : Fin (2*d) → Fin 16) : ℕ := ∑ j ∈ Icc 1 (LL d), EE F T m ω j
/-- the steps at which the output rises -/
def JJ (F : (Fin d → ℕ) → ℕ) (m : ℕ) (ω : Fin (2*d) → Fin 16) : Finset ℕ := (range d).filter fun z => Y F ω m (2*d) z < Y F ω m (2*d) (z+1)
lemma lt_card_iff {g : ℕ → ℕ} (hg : Monotone g) {c d z : ℕ} (hz : z ≤ d) : z < ((range (d+1)).filter fun z => g z ≤ c).card ↔ g z ≤ c := by
  constructor
  · intro h
    by_contra hc
    have : (range (d+1)).filter (fun z => g z ≤ c) ⊆ range z := by
      intro y hy
      rw [mem_filter] at hy
      rw [mem_range]
      by_contra h2
      have := hg (not_lt.1 h2)
      omega
    have := card_le_card this
    rw [card_range] at this; omega
  · intro h
    have : range (z+1) ⊆ (range (d+1)).filter fun z => g z ≤ c := by
      intro y hy
      rw [mem_range] at hy
      rw [mem_filter, mem_range]
      have := hg (show y ≤ z by omega)
      exact ⟨by omega, by omega⟩
    have := card_le_card this
    rw [card_range] at this; omega
lemma W_lt_iff (hF : Monotone F) {i j z : ℕ} (hj : 1 ≤ j) (hz : z ≤ d) : z < W F T ω m i j ↔ Y F ω m i z ≤ m - T j := by
  unfold W; rw [if_neg (by omega)]; exact lt_card_iff (Y_mono hF i) hz
/-- end of the `n`-th interval -/
def bb (ω : Fin (2*d) → Fin 16) (n : ℕ) : ℕ := if n < 2*d then st ω (n+1) - 1 else st ω (2*d)
lemma bb_le (n : ℕ) : bb ω n ≤ LL d := by
  unfold bb; split_ifs with h
  · have := st_le (ω := ω) (t := n+1) (by omega)
    have : 0 < 16^(2*d-(n+1)) := by positivity
    omega
  · have := st_le (ω := ω) (t := 2*d) le_rfl
    have : 0 < 16^(2*d-2*d) := by positivity
    omega
lemma bb_mono_succ {n : ℕ} (hn : n < 2*d) : bb ω n = st ω (n+1) - 1 ∧ bb ω n ≤ bb ω (n+1) := by
  have h1 : bb ω n = st ω (n+1) - 1 := by unfold bb; rw [if_pos hn]
  refine ⟨h1, ?_⟩
  rw [h1]; unfold bb; split_ifs with h
  · have := st_mono (ω := ω) (show n+1 ≤ n+1+1 by omega); omega
  · have : n+1 = 2*d := by omega
    rw [this]; omega
lemma le_SS {j : ℕ} (h : j ≤ LL d) : W F T ω m (2*d) j ≤ W F T ω m (ij ω j) j + SS F T m ω := by
  by_cases hj : j = 0
  · subst hj; simp [W]
  have : EE F T m ω j ≤ SS F T m ω := single_le_sum (f := fun j => EE F T m ω j) (fun _ _ => Nat.zero_le _) (mem_Icc.2 ⟨by omega, h⟩)
  unfold EE at this; omega
lemma ij_eq {i j : ℕ} (hi : i ≤ 2*d) (h1 : st ω i ≤ j) (h2 : i < 2*d → j < st ω (i+1)) : ij ω j = i := by
  unfold ij
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hi, fun _ => h1, fun n h3 h4 h5 => ?_⟩
  have := h2 (by omega)
  have := st_mono (ω := ω) (show i+1 ≤ n by omega)
  omega
/-- increment on one interval -/
lemma incr (hd : 0 < d) (hF : Monotone F) (hT : Thresh d T) {n : ℕ} (hn : n < 2*d) :
    W F T ω m (2*d) (bb ω (n+1)) ≤ W F T ω m (2*d) (bb ω n) + 1 + VV F T m ω n + SS F T m ω := by
  obtain ⟨h1, h2⟩ := bb_mono_succ (ω := ω) hn
  rcases h2.eq_or_lt with h | h
  · rw [← h]; omega
  have hs := st_pos (ω := ω) (n+1)
  have e : ij ω (bb ω (n+1)) = n+1 := by
    refine ij_eq (by omega) (by omega) fun h3 => ?_
    have := st_pos (ω := ω) (n+1+1)
    unfold bb; rw [if_pos h3]; omega
  have a1 := le_SS (F := F) (T := T) (m := m) (ω := ω) (bb_le (ω := ω) (n+1))
  rw [e] at a1
  have a2 := W_succ_le (T := T) (ω := ω) (m := m) hF n (bb ω (n+1))
  have hend : st ω (n+1) + 16^(2*d-1-n) ≤ LL d + 1 := by
    have := st_le (ω := ω) (t := n+1) (by omega); rwa [show 2*d-(n+1) = 2*d-1-n by omega] at this
  have hb : bb ω (n+1) ≤ st ω (n+1) + 16^(2*d-1-n) - 1 := by
    unfold bb; split_ifs with h3
    · have := st_child (ω := ω) h3
      rw [show 2*d-(n+1) = 2*d-1-n by omega] at this
      have : 0 < 16^(2*d-1-(n+1)) := by positivity
      omega
    · have : 2*d = n+1 := by omega
      rw [show 2*d-1-n = 0 by omega, this]; simp
  have a3 := W_mono (F := F) (ω := ω) (m := m) hd hT n hb (by omega)
  have a4 := W_ge (F := F) (T := T) (ω := ω) (m := m) hF (show n ≤ 2*d by omega) (bb ω n)
  unfold VV; rw [← h1]
  omega
/-- values of the marks are fixed points -/
structure Sel (d : ℕ) (F : (Fin d → ℕ) → ℕ) : Prop where
  mono : Monotone F
  diag : ∀ a, 1 ≤ a → a ≤ 2 * DD d 1 → F (fun _ => a) = a
  bdd : ∀ x, F x ≤ 2 * DD d 1
lemma W_last (hd : 0 < d) (hF : Sel d F) (hT : Thresh d T) (hm1 : DD d 1 < m) (hm2 : m ≤ 2 * DD d 1) :
    W F T ω m (2*d) (bb ω (2*d)) = d+1 := by
  have hb : bb ω (2*d) = st ω (2*d) := by unfold bb; rw [if_neg (by omega)]
  rw [hb]
  have hs := st_pos (ω := ω) (2*d)
  have hL : st ω (2*d) ≤ LL d := by rw [← hb]; exact bb_le _
  unfold W; rw [if_neg (by omega)]
  rw [filter_true_of_mem, card_range]
  intro z hz
  rw [mem_range] at hz
  have hD : DD d (st ω (2*d)) ≤ DD d 1 := DD_anti hs
  have hp := DD_pos (d := d) (st ω (2*d))
  have : Y F ω m (2*d) z ≤ F fun _ => m - DD d (st ω (2*d)) := by
    refine hF.mono fun j => ?_
    have hj := j.2
    show mk ω m (2*d) (z+j+1) ≤ _
    refine (mk_mono (show z+j.1+1 ≤ 2*d by omega)).trans ?_
    unfold mk; rw [if_pos le_rfl]
  rw [hF.diag _ (by omega) (by omega)] at this
  have := (hT _ hs hL).2
  omega
/-- the deterministic part of Lemma 3 -/
theorem count_jumps (hd : 0 < d) (hF : Sel d F) (hT : Thresh d T) (hm1 : DD d 1 < m) (hm2 : m ≤ 2 * DD d 1) :
    d ≤ (JJ F m ω).card + ∑ n ∈ range (2*d), VV F T m ω n + (2*d+1) * SS F T m ω := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, w = fun n => W F T ω m (2*d) (bb ω n) := ⟨_, rfl⟩
  have hw' : ∀ n, w n = W F T ω m (2*d) (bb ω n) := fun n => by rw [hw]
  have mon : ∀ n, n < 2*d → w n ≤ w (n+1) := by
    intro n hn; rw [hw', hw']
    exact W_mono hd hT _ (bb_mono_succ hn).2 (bb_le _)
  have h0 : w 0 ≤ SS F T m ω := by
    rw [hw']
    obtain ⟨h1, _⟩ := bb_mono_succ (ω := ω) (show 0 < 2*d by omega)
    have := le_SS (F := F) (T := T) (m := m) (ω := ω) (bb_le (ω := ω) 0)
    by_cases h : bb ω 0 = 0
    · rw [h]; simp [W]
    have e : ij ω (bb ω 0) = 0 := by
      refine ij_eq (by omega) (by rw [st_zero]; omega) fun _ => ?_
      rw [h1] at h ⊢; omega
    rw [e, W_zero hd hT (hF.diag m (by omega) hm2) hm1 ω (bb_le _)] at this
    omega
  have tel : ∀ n, n ≤ 2*d → w n ≤ ((range n).filter fun n => w n < w (n+1)).card + ∑ n ∈ range n, VV F T m ω n + (n+1) * SS F T m ω := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      have hi := incr (m := m) (ω := ω) hd hF.mono hT (show n < 2*d by omega)
      rw [← hw', ← hw'] at hi
      rw [range_add_one, filter_insert, sum_insert notMem_range_self]
      have e : (n+1+1) * SS F T m ω = (n+1) * SS F T m ω + SS F T m ω := by ring
      rw [e]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]; omega
      · omega
  have last : w (2*d) = d+1 := by rw [hw']; exact W_last hd hF hT hm1 hm2
  have mono' : ∀ a b, a ≤ b → b ≤ 2*d → w a ≤ w b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ b h ih => intro hb; exact (ih (by omega)).trans (mon b (by omega))
  have hP : ((range (2*d)).filter fun n => w n < w (n+1)).card ≤ (JJ F m ω).card + 1 := by
    have : ((range (2*d)).filter fun n => w n < w (n+1)).card ≤ (insert 0 ((JJ F m ω).image Nat.succ)).card := by
      refine card_le_card_of_injOn w ?_ ?_
      · intro n hn
        rw [mem_coe, mem_filter, mem_range] at hn
        by_cases h : w n = 0
        · rw [h]; exact mem_insert_self _ _
        refine mem_insert_of_mem (mem_image.2 ⟨w n - 1, ?_, by omega⟩)
        have hle : w (n+1) ≤ d+1 := by rw [← last]; exact mono' _ _ (by omega) le_rfl
        have hb0 : bb ω n ≠ 0 := by intro h'; apply h; rw [hw', h']; simp [W]
        have i1 := (W_lt_iff (T := T) (ω := ω) (m := m) hF.mono (i := 2*d) (j := bb ω n) (z := w n - 1) (by omega) (by omega)).1 (by rw [← hw']; omega)
        have i2 := (W_lt_iff (T := T) (ω := ω) (m := m) hF.mono (i := 2*d) (j := bb ω n) (z := w n) (by omega) (by omega)).not.1 (by rw [← hw']; omega)
        unfold JJ
        rw [mem_filter, mem_range, show w n - 1 + 1 = w n by omega]
        exact ⟨by omega, by omega⟩
      · intro a ha b hb hab
        rw [mem_coe, mem_filter, mem_range] at ha hb
        rcases lt_trichotomy a b with h | h | h
        · have := mono' (a+1) b (by omega) (by omega); omega
        · exact h
        · have := mono' (b+1) a (by omega) (by omega); omega
    exact this.trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  have := tel (2*d) le_rfl
  rw [last] at this
  omega
end OrderedCuts
