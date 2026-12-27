import ThreeOffers.Gap

/-! Three-point laws, labels and the comparison (sections 2 and 3). -/

open Finset
set_option linter.all false
namespace ThreeOffers
/-- the properties of `T t = E max (X, t)` that are used -/
structure Val (T : ℝ → ℝ) : Prop where
  mono : ∀ a t, a ≤ t → T a ≤ T t
  exc : ∀ a t, a ≤ t → T t - t ≤ T a - a
  conv : ∀ a t b, a ≤ t → t ≤ b → (b-a)*T t ≤ (b-t)*T a + (t-a)*T b
  ge : ∀ t, t ≤ T t

/-- `T ≤ d + E max (W, ·)` for a law `W` on `0, m, c` with weights `A, B - A, 1 - B` -/
def Bd (T : ℝ → ℝ) (d A B m c : ℝ) : Prop :=
  ∀ t, 0 ≤ t → T t ≤ d + (A*max 0 t + (B-A)*max m t + (1-B)*max c t)

/-- one row of (4) -/
theorem row {T : ℝ → ℝ} (hT : Val T) {d y z r u v : ℝ} (hz : 0 < z) (hr : 0 < r) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hvr : v ≤ r)
    (hur : u ≤ r) (t0 : T 0 = r+d-u) (t1 : T (r+y-v) ≤ d+(r+y)) (t2 : T (r+y+z) ≤ d+(r+y+z)) :
    ∃ A B, 0 ≤ A ∧ A ≤ B ∧ B ≤ 1 ∧ Bd T d A B (r+y-v) (r+y+z) ∧
     ((v*(y+u) ≤ z*(r-u-v) ∧ A = (y+u)/(r+y-v) ∧ B = z/(z+v)) ∨ (z*(r-u-v) ≤ v*(y+u) ∧ A = (y+u+z)/(r+y+z) ∧ B = (y+u+z)/(r+y+z))) := by
  have hm : 0 ≤ r+y-v := by linarith
  have big : ∀ t, r+y+z ≤ t → T t ≤ d + t := fun t ht => by have := hT.exc _ _ ht; linarith
  by_cases hc : z*(r-u-v) ≤ v*(y+u)
  · obtain ⟨A, hA⟩ : ∃ A, A = (y+u+z)/(r+y+z) := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    have hA1 : A ≤ 1 := by rw [hA, div_le_one (by positivity)]; linarith
    have e : A*(r+y+z) = y+u+z := by rw [hA]; field_simp
    refine ⟨A, A, hA0, le_refl _, hA1, ?_, Or.inr ⟨hc, hA, hA⟩⟩
    intro t ht
    rw [sub_self, zero_mul, max_eq_right ht]
    rcases le_total t (r+y+z) with h | h
    · rw [max_eq_left h]
      have h1 := hT.conv 0 t _ ht h
      rw [t0] at h1
      have h2 : (t-0)*T (r+y+z) ≤ t*(d+(r+y+z)) := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t2 ht
      have hpos : 0 < r+y+z := by positivity
      refine le_of_mul_le_mul_left ?_ hpos
      have h3 : (r+y+z)*(d+(A*t+0+(1-A)*(r+y+z))) = (r+y+z)*d + (A*(r+y+z))*t + ((r+y+z) - A*(r+y+z))*(r+y+z) := by ring
      rw [h3, e]
      nlinarith
    · rw [max_eq_right h]; have := big t h; linarith
  · push_neg at hc
    have hm0 : 0 < r+y-v := by
      rcases hm.eq_or_lt with h | h
      · exfalso
        have : y = 0 := by linarith
        have hv' : v = r := by linarith
        rw [this, hv'] at hc
        have : 0 ≤ r*u := by positivity
        have : 0 ≤ z*u := by positivity
        linarith
      · exact h
    obtain ⟨A, hA⟩ : ∃ A, A = (y+u)/(r+y-v) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = z/(z+v) := ⟨_, rfl⟩
    have eA : A*(r+y-v) = y+u := by rw [hA]; field_simp
    have eB : B*(z+v) = z := by rw [hB]; field_simp
    refine ⟨A, B, by rw [hA]; positivity, ?_, ?_, ?_, Or.inl ⟨hc.le, hA, hB⟩⟩
    · rw [hA, hB, div_le_div_iff₀ hm0 (by positivity)]; linarith
    · rw [hB, div_le_one (by positivity)]; linarith
    · intro t ht
      rw [max_eq_right ht]
      rcases le_total t (r+y-v) with h | h
      · rw [max_eq_left h, max_eq_left (by linarith : t ≤ r+y+z)]
        have h1 := hT.conv 0 t _ ht h
        rw [t0] at h1
        have h2 : (t-0)*T (r+y-v) ≤ t*(d+(r+y)) := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left t1 ht
        refine le_of_mul_le_mul_left ?_ hm0
        have h3 : (r+y-v)*(d+(A*t+(B-A)*(r+y-v)+(1-B)*(r+y+z))) = (r+y-v)*(d + r+y+z) + (A*(r+y-v))*t - (A*(r+y-v))*(r+y-v) - (B*(z+v))*(r+y-v) := by ring
        rw [h3, eA, eB]
        linarith
      · rw [max_eq_right h]
        rcases le_total t (r+y+z) with h' | h'
        · rw [max_eq_left h']
          have h1 := hT.conv _ t _ h h'
          have h2 := mul_le_mul_of_nonneg_left t1 (sub_nonneg.2 h')
          have h3 := mul_le_mul_of_nonneg_left t2 (sub_nonneg.2 h)
          have hpos : 0 < z+v := by positivity
          refine le_of_mul_le_mul_left ?_ hpos
          have h4 : (z+v)*(d+(A*t+(B-A)*t+(1-B)*(r+y+z))) = (z+v)*(d+(r+y+z)) + (B*(z+v))*(t-(r+y+z)) := by ring
          rw [h4, eB]
          have h5 : (r+y+z)-(r+y-v) = z+v := by ring
          rw [h5] at h1
          linarith
        · rw [max_eq_right h']; have := big t h'; linarith

/-- what is used about `M = E max (X₀, X₁, X₂)`: `X₀` and `X₁` can be replaced by laws on three points -/
def Mix (T0 T1 T2 : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ d A B m c d' A' B' m' c' : ℝ, 0 ≤ A → A ≤ B → B ≤ 1 → 0 ≤ A' → A' ≤ B' → B' ≤ 1 → 0 ≤ m → 0 ≤ c → 0 ≤ m' → 0 ≤ c' →
    Bd T0 d A B m c → Bd T1 d' A' B' m' c' →
    M ≤ d + d' + (A*(A'*T2 (max 0 0) + (B'-A')*T2 (max 0 m') + (1-B')*T2 (max 0 c'))
      + (B-A)*(A'*T2 (max m 0) + (B'-A')*T2 (max m m') + (1-B')*T2 (max m c'))
      + (1-B)*(A'*T2 (max c 0) + (B'-A')*T2 (max c m') + (1-B')*T2 (max c c')))

/-- the case of sorted losses `x ≤ y ≤ z` with `z > 0`, `r > 0` -/
theorem sorted {T0 T1 T2 : ℝ → ℝ} (h0 : Val T0) (h1 : Val T1) (h2 : Val T2) {M x y z r u v : ℝ} (hM : Mix T0 T1 T2 M)
    (hz : 0 < z) (hr : 0 < r) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hu : 0 ≤ u) (hur : u ≤ r) (hv : 0 ≤ v) (hvr : v ≤ r)
    (m0 : T0 0 = r+x-u) (m1 : T1 0 = r+y-v) (m2 : T2 0 ≤ r+z)
    (a1 : T0 (r+y-v) ≤ r+y+x) (a2 : T0 (r+y+z) ≤ r+y+z+x) (b1 : T1 (r+x-u) ≤ r+x+y) (b2 : T1 (r+x+z) ≤ r+x+z+y)
    (c0 : T2 (r+x-u) ≤ r+x+z) (c1 : T2 (r+y-v) ≤ r+y+z) (c2 : T2 (r+x+y) ≤ r+x+y+z) :
    4*M ≤ 5*(r+x+y+z) := by
  have hy : 0 ≤ y := hx.trans hxy
  obtain ⟨A, B, p1, p2, p3, p4, p5⟩ := row h0 hz hr hy hu hv hvr hur m0 (by linarith) (by linarith)
  obtain ⟨H, K, q1, q2, q3, q4, q5⟩ := row h1 (d := y) (y := x) (u := v) (v := u) hz hr hx hv hu hur hvr m1 (by linarith) (by linarith)
  have g := scalar hz hr hx hxy hyz hu hur hv hvr p5 (by
    rcases q5 with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inl ⟨by linarith, b, c⟩
    · exact Or.inr ⟨by linarith, b, c⟩)
  have hm := hM _ _ _ _ _ _ _ _ _ _ p1 p2 p3 q1 q2 q3 (by linarith) (by linarith) (by linarith) (by linarith) p4 q4
  -- values of `T2` at the points
  have e0 : T2 0 ≤ (r+z) + 0 := by linarith
  have e1 : T2 (r+y-v) ≤ (r+z) + y := by linarith
  have e2 : T2 (r+y+z) ≤ (r+z) + (y+z) := by have := h2.exc (r+x+y) (r+y+z) (by linarith); linarith
  have f1 : T2 (r+x-u) ≤ (r+z) + x := by linarith
  have f2 : T2 (r+x+z) ≤ (r+z) + (x+z) := by have := h2.exc (r+x+y) (r+x+z) (by linarith); linarith
  have mx : ∀ a b s t l : ℝ, T2 a ≤ (r+z)+s → T2 b ≤ (r+z)+t → s ≤ l → t ≤ l → T2 (max a b) ≤ (r+z)+l := by
    intro a b s t l h h' hs ht
    rcases max_choice a b with e | e <;> rw [e] <;> linarith
  have w1 := sub_nonneg.2 p2; have w2 := sub_nonneg.2 p3; have w3 := sub_nonneg.2 q2; have w4 := sub_nonneg.2 q3
  have t := fun (w w' a l : ℝ) (hw : 0 ≤ w) (hw' : 0 ≤ w') (h : T2 a ≤ (r+z)+l) => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hw') hw
  have s1 := t _ _ _ _ p1 q1 (mx 0 0 0 0 0 e0 e0 le_rfl le_rfl)
  have s2 := t _ _ _ _ p1 w3 (mx 0 (r+x-u) 0 x x e0 f1 hx le_rfl)
  have s3 := t _ _ _ _ p1 w4 (mx 0 (r+x+z) 0 (x+z) (x+z) e0 f2 (by linarith) le_rfl)
  have s4 := t _ _ _ _ w1 q1 (mx (r+y-v) 0 y 0 y e1 e0 le_rfl hy)
  have s5 := t _ _ _ _ w1 w3 (mx (r+y-v) (r+x-u) y x y e1 f1 le_rfl hxy)
  have s6 := t _ _ _ _ w1 w4 (mx (r+y-v) (r+x+z) y (x+z) (x+z) e1 f2 (by linarith) le_rfl)
  have s7 := t _ _ _ _ w2 q1 (mx (r+y+z) 0 (y+z) 0 (y+z) e2 e0 le_rfl (by linarith))
  have s8 := t _ _ _ _ w2 w3 (mx (r+y+z) (r+x-u) (y+z) x (y+z) e2 f1 le_rfl (by linarith))
  have s9 := t _ _ _ _ w2 w4 (mx (r+y+z) (r+x+z) (y+z) (x+z) (y+z) e2 f2 le_rfl (by linarith))
  unfold GG at g
  linarith

/-- the theorem for sorted losses, in the variables of the paper: `cᵢ` are the continuation values -/
theorem det {T0 T1 T2 : ℝ → ℝ} (h0 : Val T0) (h1 : Val T1) (h2 : Val T2) {M V c0 c1 c2 d0 d1 d2 : ℝ} (hM : Mix T0 T1 T2 M)
    (n0 : 0 ≤ T0 0) (n1 : 0 ≤ T1 0) (n2 : 0 ≤ T2 0)
    (k01 : T1 (T2 0) ≤ c0) (k02 : T2 (T1 0) ≤ c0) (k10 : T0 (T2 0) ≤ c1) (k12 : T2 (T0 0) ≤ c1) (k20 : T0 (T1 0) ≤ c2) (k21 : T1 (T0 0) ≤ c2)
    (v0 : T0 c0 ≤ V) (v1 : T1 c1 ≤ V) (v2 : T2 c2 ≤ V)
    (e0 : d0 = min (min (V-c0) (T0 0)) (min (c1-T2 0) (c2-T1 0)))
    (e1 : d1 = min (min (V-c1) (T1 0)) (min (c0-T2 0) (c2-T0 0)))
    (e2 : d2 = min (min (V-c2) (T2 0)) (min (c0-T1 0) (c1-T0 0)))
    (o1 : d0 ≤ d1) (o2 : d1 ≤ d2) : 4*M ≤ 5*V := by
  have ge0 := h0.ge; have ge1 := h1.ge; have ge2 := h2.ge
  -- continuation values are at least the means
  have m01 : T1 0 ≤ c0 := by have := h1.mono _ _ n2; linarith
  have m02 : T2 0 ≤ c0 := by have := h2.mono _ _ n1; linarith
  have m10 : T0 0 ≤ c1 := by have := h0.mono _ _ n2; linarith
  have m12 : T2 0 ≤ c1 := by have := h2.mono _ _ n0; linarith
  have m20 : T0 0 ≤ c2 := by have := h0.mono _ _ n1; linarith
  have m21 : T1 0 ≤ c2 := by have := h1.mono _ _ n0; linarith
  have a0 : d0 ≤ V-c0 ∧ d0 ≤ T0 0 ∧ d0 ≤ c1-T2 0 ∧ d0 ≤ c2-T1 0 := by
    rw [e0]; simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  have a1 : d1 ≤ V-c1 ∧ d1 ≤ T1 0 ∧ d1 ≤ c0-T2 0 ∧ d1 ≤ c2-T0 0 := by
    rw [e1]; simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  have a2 : d2 ≤ V-c2 ∧ d2 ≤ T2 0 ∧ d2 ≤ c0-T1 0 ∧ d2 ≤ c1-T0 0 := by
    rw [e2]; simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  -- the excess at the continuation value is at most the loss
  have x0 : T0 c0 - c0 ≤ d0 := by
    rw [e0]
    refine le_min (le_min (by linarith) ?_) (le_min ?_ ?_)
    · have := h0.exc 0 c0 (by linarith); linarith
    · have := h0.exc _ _ m02; linarith
    · have := h0.exc _ _ m01; linarith
  have x1 : T1 c1 - c1 ≤ d1 := by
    rw [e1]
    refine le_min (le_min (by linarith) ?_) (le_min ?_ ?_)
    · have := h1.exc 0 c1 (by linarith); linarith
    · have := h1.exc _ _ m12; linarith
    · have := h1.exc _ _ m10; linarith
  have x2 : T2 c2 - c2 ≤ d2 := by
    rw [e2]
    refine le_min (le_min (by linarith) ?_) (le_min ?_ ?_)
    · have := h2.exc 0 c2 (by linarith); linarith
    · have := h2.exc _ _ m21; linarith
    · have := h2.exc _ _ m20; linarith
  obtain ⟨a01, a02, a03, a04⟩ := a0
  obtain ⟨a11, a12, a13, a14⟩ := a1
  obtain ⟨a21, a22, a23, a24⟩ := a2
  have d0n : 0 ≤ d0 := by have := ge0 c0; linarith
  -- values at `Cᵢ = V - dᵢ`
  have y0 : T0 (V-d0) ≤ V := by have := h0.exc c0 (V-d0) (by linarith); linarith
  have y1 : T1 (V-d1) ≤ V := by have := h1.exc c1 (V-d1) (by linarith); linarith
  have y2 : T2 (V-d2) ≤ V := by have := h2.exc c2 (V-d2) (by linarith); linarith
  -- trivial bound `M ≤ m₀ + m₁ + m₂`
  have triv : M ≤ T0 0 + T1 0 + T2 0 := by
    have b : ∀ T : ℝ → ℝ, Val T → Bd T (T 0) 1 1 0 0 := by
      intro T hT t ht
      have := hT.exc 0 t ht
      rw [max_eq_right ht]; linarith
    have := hM _ 1 1 0 0 _ 1 1 0 0 zero_le_one le_rfl le_rfl zero_le_one le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (b _ h0) (b _ h1)
    simp only [max_self] at this
    linarith
  have hr0 : 0 ≤ V - (d0+d1+d2) := by linarith
  rcases hr0.eq_or_lt with hr | hr
  · linarith
  rcases (show 0 ≤ d2 by linarith).eq_or_lt with hz | hz
  · -- no loss at all
    have z1 : d1 = 0 := by linarith
    have z0 : d0 = 0 := by linarith
    have b : ∀ T : ℝ → ℝ, Val T → T V ≤ V → Bd T 0 0 0 0 V := by
      intro T hT hV t ht
      rcases le_total t V with h | h
      · rw [max_eq_left h]; have := hT.mono _ _ h; linarith
      · rw [max_eq_right h]; have := hT.exc _ _ h; linarith
    rw [z0, sub_zero] at y0; rw [z1, sub_zero] at y1; rw [← hz, sub_zero] at y2
    have hV : 0 ≤ V := by linarith
    have := hM _ 0 0 0 V _ 0 0 0 V le_rfl le_rfl zero_le_one le_rfl le_rfl zero_le_one le_rfl hV le_rfl hV (b _ h0 y0) (b _ h1 y1)
    simp only [max_self] at this
    linarith
  · have key := sorted h0 h1 h2 (x := d0) (y := d1) (z := d2) (r := V-(d0+d1+d2)) (u := V-(d0+d1+d2)+d0-T0 0) (v := V-(d0+d1+d2)+d1-T1 0) hM hz hr d0n o1 o2
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by linarith)
      (by rw [show V-(d0+d1+d2)+d1-(V-(d0+d1+d2)+d1-T1 0) = T1 0 by ring]; linarith)
      (by rw [show V-(d0+d1+d2)+d1+d2 = V-d0 by ring]; linarith)
      (by rw [show V-(d0+d1+d2)+d0-(V-(d0+d1+d2)+d0-T0 0) = T0 0 by ring]; linarith)
      (by rw [show V-(d0+d1+d2)+d0+d2 = V-d1 by ring]; linarith)
      (by rw [show V-(d0+d1+d2)+d0-(V-(d0+d1+d2)+d0-T0 0) = T0 0 by ring]; linarith)
      (by rw [show V-(d0+d1+d2)+d1-(V-(d0+d1+d2)+d1-T1 0) = T1 0 by ring]; linarith)
      (by rw [show V-(d0+d1+d2)+d0+d1 = V-d2 by ring]; linarith)
    linarith
end ThreeOffers
