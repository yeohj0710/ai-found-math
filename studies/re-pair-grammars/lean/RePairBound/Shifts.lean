import RePairBound.Windows

/-! Cuts that stop being common, and blocks that agree with their own shift (sections 6 and 7). -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
/-- three consecutive equal tokens of length `p` -/
def Cube (H : Run w n R) (t : ℕ) (a p : ℤ) : Prop := 0 < p ∧ Adj (H.C t) a (a+p) ∧ Adj (H.C t) (a+p) (a+2*p) ∧ Adj (H.C t) (a+2*p) (a+3*p) ∧ ∀ i, 0 ≤ i → i < 2*p → w (a+i) = w (a+i+p)
/-- a step that makes the square or the cube of such a token -/
def Special (H : Run w n R) (r : ℕ) : Prop := ∃ t ≤ R, ∃ a p, Cube H t a p ∧ ∃ b ∈ H.C r \ H.C (r+1), ∃ a' c', Adj (H.C r) a' b ∧ Adj (H.C r) b c' ∧ (c' - a' = 2*p ∨ c' - a' = 3*p) ∧
  ∀ i, 0 ≤ i → i < c' - a' → w (a'+i) = w (a + i % p)
lemma per_mod {a p L : ℤ} (hp : 0 < p) (h : ∀ i, 0 ≤ i → i < L → w (a+i) = w (a+i+p)) : ∀ i, 0 ≤ i → i < L + p → w (a+i) = w (a + i % p) := by
  have key : ∀ k : ℕ, (k:ℤ) < L + p → w (a+k) = w (a + (k:ℤ) % p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases h1 : (k:ℤ) < p
      · rw [Int.emod_eq_of_lt (by omega) h1]
      · have h2 := ih (k - p.toNat) (by omega) (by omega)
        have h3 := h ((k:ℤ)-p) (by omega) (by omega)
        have e : ((k - p.toNat : ℕ) : ℤ) = k - p := by omega
        rw [e, Int.sub_emod_right] at h2
        rw [← h2, h3]; congr 1; ring
  intro i h1 h2
  have := key i.toNat (by omega); rwa [Int.toNat_of_nonneg h1] at this
/-- a cut that is common in `u` before step `r` and not after it, and survives here -/
lemma lost_single {r : ℕ} (hr : r < R) {u : B.V} {o e1 e e2 : ℤ} (ho : o ∈ B.Occ u) (h1 : e1 ∈ Com H B r u) (h0 : e ∈ Com H B r u) (h2 : e2 ∈ Com H B r u) (l1 : e1 < e) (l2 : e < e2)
    (hs : o + e ∈ H.C (r+1)) (hl : e ∉ Com H B (r+1) u) :
    ∃ p, 0 < p ∧ Adj (H.C r) (o+e-2*p) (o+e-p) ∧ Adj (H.C r) (o+e-p) (o+e) ∧ Adj (H.C r) (o+e) (o+e+p) ∧ H.x r = wd w (o+e-p) (o+e) ∧ H.y r = wd w (o+e-p) (o+e) ∧
      (∀ i, 0 ≤ i → i < 2*p → w (o+e-2*p+i) = w (o+e-2*p+i+p)) ∧ ∃ o' ∈ B.Occ u, o'+e ∈ H.C r \ H.C (r+1) ∧ Adj (H.C r) (o'+e-p) (o'+e) ∧ Adj (H.C r) (o'+e) (o'+e+p) := by
  have : ∃ o' ∈ B.Occ u, o' + e ∉ H.C (r+1) := by
    by_contra hc; push Not at hc; exact hl ⟨h0.1, h0.2.1, hc⟩
  obtain ⟨o', ho', hn⟩ := this
  have hm : o' + e ∈ H.C r \ H.C (r+1) := mem_sdiff.2 ⟨h0.2.2 o' ho', hn⟩
  obtain ⟨a, c, k1, k2, k3, k4, k5, k6⟩ := H.removed hr hm
  have m1 := k1.2.2.2 _ (h1.2.2 o' ho'); have m2 := k2.2.2.2 _ (h2.2.2 o' ho')
  have m3 := k1.2.2.1; have m4 := k2.2.2.1
  have raw : Same w o' o (B.len u) := B.raw u o' ho' o ho
  have ag : Ag (H.C r) (H.C r) (o'+e1) (o+e1) (e2-e1) := by
    intro d d1 d2
    have := com_ag H B hr.le h1 h2 ho' ho le_rfl (d := e1+d) (by omega) (by omega)
    rwa [← add_assoc, ← add_assoc] at this
  have t1 := adj_tr ag (d1 := a-o'-e1) (d2 := e-e1) (by omega) (by omega) (by rw [show o'+e1+(a-o'-e1) = a by ring, show o'+e1+(e-e1) = o'+e by ring]; exact k1)
  have t2 := adj_tr ag (d1 := e-e1) (d2 := c-o'-e1) (by omega) (by omega) (by rw [show o'+e1+(c-o'-e1) = c by ring, show o'+e1+(e-e1) = o'+e by ring]; exact k2)
  have b1 := h1.1; have b2 := h2.2.1
  have hsite := site_tr (x := H.x r) (y := H.y r) (raw.sub (p := e1) (m := e2-e1) b1 (by omega)) ag (d0 := 0) (d := e-e1) (e := e2-e1) le_rfl (by omega) (by omega) le_rfl
    (by rw [add_zero]; exact h1.2.2 o' ho') (by rw [show o'+e1+(e2-e1) = o'+e2 by ring]; exact h2.2.2 o' ho') ⟨a, c, by rw [show o'+e1+(e-e1) = o'+e by ring]; exact k1, by rw [show o'+e1+(e-e1) = o'+e by ring]; exact k2, by rw [show o'+e1+(e-e1) = o'+e by ring]; exact k3, by rw [show o'+e1+(e-e1) = o'+e by ring]; exact k4⟩
  rw [show o+e1+(e-e1) = o+e by ring] at hsite t1 t2
  have st := (H.st r hr).2 (o+e) (h0.2.2 o ho)
  have : ¬ ∀ a, Adj (H.C r) a (o+e) → a ∈ (H.C (r+1) : Set ℤ) := fun h => (st.2 ⟨hsite, h⟩) hs
  push Not at this
  obtain ⟨q, q1, q2⟩ := this
  obtain ⟨g, g', j1, j2, j3, j4, _, _⟩ := H.removed hr (mem_sdiff.2 ⟨mem_coe.1 q1.1, q2⟩)
  obtain rfl := j2.right q1
  obtain ⟨z, z', i1, i2, i3, i4⟩ := hsite
  obtain rfl := i1.left q1
  obtain rfl := i1.left t1; obtain rfl := i2.right t2
  have o1 := j1.2.2.1; have o2 := i1.2.2.1; have o3 := i2.2.2.1
  obtain ⟨u1, u2⟩ := (wd_eq o1.le o2.le).1 (j3.trans i3.symm)
  obtain ⟨u3, u4⟩ := (wd_eq o2.le o3.le).1 (j4.trans i4.symm)
  refine ⟨e-(a-o'), by omega, ?_, ?_, ?_, ?_, ?_, ?_, o', ho', hm, ?_, ?_⟩
  · convert j1 using 1 <;> omega
  · convert i1 using 1; omega
  · convert i2 using 1; omega
  · rw [← i3]; congr 1; ring
  · rw [← j4]; congr 1; ring
  · intro i i1' i2'
    by_cases h : i < e-(a-o')
    · have := u2 i i1' (by omega); convert this using 2 <;> omega
    · have := u4 (i-(e-(a-o'))) (by omega) (by omega); convert this using 2 <;> omega
  · convert k1 using 1; omega
  · convert k2 using 1; omega
lemma lost_special {r : ℕ} (hr : r < R) {u : B.V} {o e1 e e2 : ℤ} (ho : o ∈ B.Occ u) (h1 : e1 ∈ Com H B r u) (h0 : e ∈ Com H B r u) (h2 : e2 ∈ Com H B r u) (l1 : e1 < e) (l2 : e < e2)
    (hs : o + e ∈ H.C (r+1)) (hl : e ∉ Com H B (r+1) u) : Special H r := by
  obtain ⟨p, p0, a1, a2, a3, x1, y1, per, o', ho', hm, b1, b2⟩ := lost_single hr ho h1 h0 h2 l1 l2 hs hl
  obtain ⟨a, c, k1, k2, k3, k4, _⟩ := H.removed hr hm
  obtain rfl := k1.left b1; obtain rfl := k2.right b2
  have g1 := (wd_eq (by omega) (by omega)).1 (k3.trans x1); have g2 := (wd_eq (by omega) (by omega)).1 (k4.trans y1)
  refine ⟨r, hr.le, o+e-2*p, p, ⟨p0, by convert a1 using 1; ring, by convert a2 using 1 <;> ring, by convert a3 using 1 <;> ring, per⟩, o'+e, hm, _, _, b1, b2, Or.inl (by ring), ?_⟩
  intro i i1 i2
  have pm := per_mod p0 per
  by_cases h : i < p
  · have := g1.2 i i1 (by omega)
    rw [this]
    have q := pm (p+i) (by omega) (by omega)
    rw [show (p+i) % p = i % p by rw [add_comm]; exact Int.add_emod_right i p] at q
    rw [← q]; congr 1; ring
  · have := g2.2 (i-p) (by omega) (by omega)
    rw [show o'+e-p+i = o'+e+(i-p) by ring, this]
    rw [← pm i (by omega) (by omega)]; congr 1; ring
/-- a token pattern that agrees with its shift by its first token is uniform -/
lemma shift_right {S : Set ℤ} {c q L : ℤ} (hq : 0 < q) (hL : 0 ≤ L) (h : Adj S c (c+q)) (sh : ∀ d, 0 ≤ d → d ≤ L → (c+d ∈ S ↔ c+q+d ∈ S)) (hc : c+L ∈ S) :
    ∃ k : ℕ, L = k*q ∧ ∀ i : ℕ, i ≤ k → Adj S (c+i*q) (c+(i+1)*q) := by
  have key : ∀ i : ℕ, (i:ℤ)*q ≤ L → Adj S (c+i*q) (c+(i+1)*q) := by
    intro i
    induction i with
    | zero => intro _; simpa using h
    | succ i ih =>
      intro hi; push_cast at hi ⊢
      have e : ((i:ℤ)+1)*q = i*q+q := by ring
      have := ih (by omega)
      have p0 : 0 ≤ (i:ℤ)*q := by positivity
      have t := adj_tr (S := S) (S1 := S) (a := c) (a' := c+q) (l := L) sh (d1 := i*q) (d2 := (i+1)*q) p0 hi this
      convert t using 1 <;> ring
  refine ⟨(L/q).toNat, ?_, fun i hi => key i ?_⟩
  · have e0 : ((L/q).toNat : ℤ) = L/q := Int.toNat_of_nonneg (Int.ediv_nonneg hL hq.le)
    have d1 := Int.ediv_mul_le L hq.ne'
    have d2 := Int.lt_ediv_add_one_mul_self L hq
    have a := key (L/q).toNat (by rw [e0]; exact d1)
    rw [e0] at a ⊢
    have := a.2.2.2 _ hc; omega
  · have e0 : ((L/q).toNat : ℤ) = L/q := Int.toNat_of_nonneg (Int.ediv_nonneg hL hq.le)
    have d1 := Int.ediv_mul_le L hq.ne'
    have : (i:ℤ) ≤ L/q := by omega
    exact (mul_le_mul_of_nonneg_right this hq.le).trans d1
lemma shift_left {S : Set ℤ} {c q L : ℤ} (hq : 0 < q) (hL : 0 ≤ L) (h : Adj S (c+L) (c+L+q)) (sh : ∀ d, 0 ≤ d → d ≤ L → (c+d ∈ S ↔ c+q+d ∈ S)) (hc : c+q ∈ S) :
    ∃ k : ℕ, L = k*q ∧ ∀ i : ℕ, i ≤ k → Adj S (c+i*q) (c+(i+1)*q) := by
  have key : ∀ i : ℕ, (i:ℤ)*q ≤ L → Adj S (c+L-i*q) (c+L-i*q+q) := by
    intro i
    induction i with
    | zero => intro _; simpa using h
    | succ i ih =>
      intro hi; push_cast at hi ⊢
      have e : ((i:ℤ)+1)*q = i*q+q := by ring
      have := ih (by omega)
      have p0 : 0 ≤ (i:ℤ)*q := by positivity
      have t := adj_tr (S := S) (S1 := S) (a := c+q) (a' := c) (l := L) (fun d h1 h2 => (sh d h1 h2).symm) (d1 := L-(i+1)*q) (d2 := L-(i+1)*q+q) (by omega) (by omega)
        (by convert this using 1 <;> rw [e] <;> ring)
      convert t using 1 <;> ring
  have e0 : ((L/q).toNat : ℤ) = L/q := Int.toNat_of_nonneg (Int.ediv_nonneg hL hq.le)
  have d1 := Int.ediv_mul_le L hq.ne'
  have d2 := Int.lt_ediv_add_one_mul_self L hq
  have a := key (L/q).toNat (by rw [e0]; exact d1)
  have LL : L = L/q*q := by
    rw [e0] at a
    have h0 : c ∈ S := by have := (sh 0 le_rfl hL).2 (by rwa [add_zero]); rwa [add_zero] at this
    have e3 : (L/q+1)*q = L/q*q+q := by ring
    by_contra hn
    have := a.2.2.2 _ hc; omega
  refine ⟨(L/q).toNat, by rw [e0]; exact LL, fun i hi => ?_⟩
  have hi' : (i:ℤ) ≤ L/q := by omega
  have := key ((L/q).toNat - i) (by
    have e4 : (((L/q).toNat - i : ℕ) : ℤ) = L/q - i := by omega
    rw [e4, sub_mul]; have : 0 ≤ (i:ℤ)*q := by positivity
    omega)
  have e4 : (((L/q).toNat - i : ℕ) : ℤ) = L/q - i := by omega
  rw [e4, sub_mul, ← LL] at this
  convert this using 1 <;> ring
/-- blocks that are powers of one token give many disjoint pairs, or a special step -/
lemma uniform_false {s r : ℕ} (hsr : s ≤ r) (hr : r < R) (hns : ¬ Special H r) (hf : H.f s < 2 * H.f r) {c q : ℤ} {k : ℕ} (hq : 0 < q) (hk : 2 ≤ k)
    (un : ∀ i : ℕ, i ≤ k → Adj (H.C s) (c+i*q) (c+(i+1)*q)) (per : ∀ i, 0 ≤ i → i < k*q → w (c+i) = w (c+i+q))
    {m β : ℤ} (hβ : β = c ∨ β = c+q) (hm : m ∈ H.C r \ H.C (r+1)) (a1 : Adj (H.C r) β m) (a2 : Adj (H.C r) m (β+k*q)) : False := by
  have kq : 2*q ≤ k*q := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hq.le
  have pm := per_mod hq per
  have pβ : ∀ i, 0 ≤ i → i < k*q → w (β+i) = w (c + i % q) := by
    intro i i1 i2
    rcases hβ with rfl | rfl
    · exact pm i i1 (by omega)
    · have := pm (q+i) (by omega) (by omega)
      rw [show (q+i) % q = i % q by rw [add_comm]; exact Int.add_emod_right i q] at this
      rw [← this]; congr 1; ring
  have cube : Cube H s c q := by
    refine ⟨hq, ?_, ?_, ?_, fun i i1 i2 => per i i1 (by omega)⟩
    · have := un 0 (by omega); push_cast at this; convert this using 1 <;> ring
    · have := un 1 (by omega); push_cast at this; convert this using 1 <;> ring
    · have := un 2 (by omega); push_cast at this; convert this using 1 <;> ring
  by_cases k4 : k ≤ 3
  · refine hns ⟨s, by omega, c, q, cube, m, hm, β, _, a1, a2, ?_, fun i i1 i2 => pβ i i1 (by omega)⟩
    have : k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl
    · left; push_cast; ring
    · right; push_cast; ring
  push Not at k4
  have kq4 : 4*q ≤ k*q := mul_le_mul_of_nonneg_right (by exact_mod_cast k4) hq.le
  -- the block of `m` at time `s`
  have uβ : ∀ i : ℕ, i < k → Adj (H.C s) (β+i*q) (β+(i+1)*q) := by
    intro i hi
    rcases hβ with rfl | rfl
    · exact un i hi.le
    · have := un (i+1) (by omega); push_cast at this; convert this using 1 <;> ring
  have key : ∀ m' ∈ H.C r \ H.C (r+1), ∃ a, Adj (H.C r) a m' ∧ (∃ c', Adj (H.C r) m' c' ∧ c' = a + k*q) ∧ (∀ i : ℕ, i < k → Adj (H.C s) (a+i*q) (a+(i+1)*q)) ∧ ∀ i, 0 ≤ i → i < k*q → w (a+i) = w (c + i % q) := by
    intro m' hm'
    obtain ⟨g, g', j1, j2, j3, j4, j5, j6⟩ := H.removed hr hm'
    obtain ⟨g0, g0', i1, i2, i3, i4, i5, i6⟩ := H.removed hr hm
    obtain rfl := i1.left a1; obtain rfl := i2.right a2
    have o1 := j1.2.2.1; have o2 := j2.2.2.1; have o3 := i1.2.2.1; have o4 := i2.2.2.1
    obtain ⟨v1, v2⟩ := (wd_eq o3.le o1.le).1 (i3.trans j3.symm)
    obtain ⟨v3, v4⟩ := (wd_eq o4.le o2.le).1 (i4.trans j4.symm)
    have raw : Same w g0 g (k*q) := by
      intro i h1 h2
      by_cases h : i < m - g0
      · exact v2 i h1 h
      · have := v4 (i-(m-g0)) (by omega) (by omega); convert this using 2 <;> omega
    have ag := H.replay (T := r+1) (by omega) (by omega) raw i5 i6 j5 (by rw [show g+(k*q) = g' by omega]; exact j6) s (by omega)
    refine ⟨g, j1, ⟨g', j2, by omega⟩, fun i hi => ?_, fun i h1 h2 => (raw i h1 h2).symm.trans (pβ i h1 h2)⟩
    have h1 : ((i:ℤ)+1)*q ≤ k*q := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hq.le
    exact adj_tr ag (by positivity) h1 (uβ i hi)
  choose! a ha1 ha2 ha3 ha4 using key
  have sepa : ∀ m1 ∈ H.C r \ H.C (r+1), ∀ m2 ∈ H.C r \ H.C (r+1), m1 < m2 → a m1 + k*q ≤ a m2 := by
    intro m1 h1 m2 h2 hlt
    obtain ⟨c1, c2, c3⟩ := ha2 m1 h1
    have := (ha1 m2 h2).2.2.2 _ (ha1 m1 h1).2.1
    rcases this with h | h
    · rcases c2.2.2.2 _ (ha1 m2 h2).1 with h' | h'
      · have : a m2 = m1 := by omega
        exact absurd (this ▸ ha1 m2 h2) (H.nonadj hr m1 h1 m2 h2)
      · omega
    · omega
  obtain ⟨D, hD⟩ : ∃ D, D = (H.C r \ H.C (r+1)).image (fun m => a m + q) ∪ (H.C r \ H.C (r+1)).image (fun m => a m + 3*q) := ⟨_, rfl⟩
  have ainj : ∀ m1 ∈ H.C r \ H.C (r+1), ∀ m2 ∈ H.C r \ H.C (r+1), a m1 = a m2 → m1 = m2 := by
    intro m1 h1 m2 h2 h
    rcases lt_trichotomy m1 m2 with h3 | h3 | h3
    · have := sepa m1 h1 m2 h2 h3; omega
    · exact h3
    · have := sepa m2 h2 m1 h1 h3; omega
  have cD : D.card = 2 * H.f r := by
    rw [hD, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn]
    · unfold Run.f; ring
    · intro m1 h1 m2 h2 h; exact ainj m1 h1 m2 h2 (by simp only at h; omega)
    · intro m1 h1 m2 h2 h; exact ainj m1 h1 m2 h2 (by simp only at h; omega)
    · rw [disjoint_left]; intro z h1 h2
      rw [mem_image] at h1 h2
      obtain ⟨m1, h1, e1⟩ := h1; obtain ⟨m2, h2, e2⟩ := h2
      rcases lt_trichotomy m1 m2 with h3 | h3 | h3
      · have := sepa m1 h1 m2 h2 h3; omega
      · subst h3; omega
      · have := sepa m2 h2 m1 h1 h3; omega
  have mD : ∀ z ∈ D, ∃ m ∈ H.C r \ H.C (r+1), (z = a m + q ∨ z = a m + 3*q) := by
    intro z hz; rw [hD, mem_union, mem_image, mem_image] at hz
    rcases hz with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
    · exact ⟨m, h1, Or.inl h2.symm⟩
    · exact ⟨m, h1, Or.inr h2.symm⟩
  have := H.mx s (by omega) (wd w c (c+q)) (wd w c (c+q)) D (fun z hz => ?_) (fun z hz z' hz' hzz => ?_)
  · rw [cD] at this; have e : H.f s = (H.C s \ H.C (s+1)).card := rfl
    omega
  · obtain ⟨m, h1, h2⟩ := mD z hz
    have word : ∀ i : ℕ, i < k → wd w (a m + i*q) (a m + (i+1)*q) = wd w c (c+q) := by
      intro i hi
      have h3 : ((i:ℤ)+1)*q ≤ k*q := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hq.le
      have e : ((i:ℤ)+1)*q = i*q+q := by ring
      have p0 : 0 ≤ (i:ℤ)*q := by positivity
      rw [wd_eq (by omega) (by omega)]
      refine ⟨by omega, fun t t1 t2 => ?_⟩
      have := ha4 m h1 (i*q+t) (by omega) (by omega)
      rw [← add_assoc] at this
      rw [this, show ((i:ℤ)*q+t) % q = t by rw [add_comm, Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt t1 (by omega)]
    rcases h2 with rfl | rfl
    · have t0 := ha3 m h1 0 (by omega); have t1 := ha3 m h1 1 (by omega)
      have w0 := word 0 (by omega); have w1 := word 1 (by omega)
      push_cast at t0 t1 w0 w1
      refine ⟨_, _, by convert t0 using 1 <;> try ring, by convert t1 using 1 <;> try ring, ?_, ?_⟩
      · rw [← w0]; congr 1 <;> try ring
      · rw [← w1]; congr 1 <;> try ring
    · have t0 := ha3 m h1 2 (by omega); have t1 := ha3 m h1 3 (by omega)
      have w0 := word 2 (by omega); have w1 := word 3 (by omega)
      push_cast at t0 t1 w0 w1
      refine ⟨_, _, by convert t0 using 1 <;> try ring, t1, ?_, ?_⟩
      · exact w0
      · rw [← w1]
  · obtain ⟨m, h1, h2⟩ := mD z hz; obtain ⟨m', h1', h2'⟩ := mD z' hz'
    have t0 := ha3 m h1 0 (by omega); have t1 := ha3 m h1 1 (by omega); have t2 := ha3 m h1 2 (by omega); have t3 := ha3 m h1 3 (by omega)
    have t0' := ha3 m' h1' 0 (by omega); have t2' := ha3 m' h1' 2 (by omega)
    push_cast at t0 t1 t2 t3 t0' t2'
    have lt := hzz.2.2.1
    -- the cut before `z'` is not in `D`
    have pz : Adj (H.C s) (z'-q) z' := by
      rcases h2' with rfl | rfl
      · convert t0' using 1 <;> ring
      · convert t2' using 1 <;> ring
    have ez := pz.left hzz
    rcases lt_trichotomy m m' with h3 | h3 | h3
    · have := sepa m h1 m' h1' h3; omega
    · subst h3; omega
    · have := sepa m' h1' m h1 h3; omega
end RP
