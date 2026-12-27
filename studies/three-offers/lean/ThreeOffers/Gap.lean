import ThreeOffers.Regions

/-! The inequality (5) and the reduction to active middle points (section 4). -/

set_option linter.all false
namespace ThreeOffers
/-- the gap (5) of the paper -/
noncomputable def GG (x y z r A B H K : ℝ) : ℝ :=
  r + x - 3*(z+y) + 4*(B*K*(z-y+x) + (B+A*K)*(y-x) + A*H*x)

lemma GG_mono {x y z r A B H K A' B' H' K' : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hA : 0 ≤ A') (hB : 0 ≤ B') (hH : 0 ≤ H') (hK : 0 ≤ K')
    (a : A' ≤ A) (b : B' ≤ B) (h : H' ≤ H) (k : K' ≤ K) (h0 : 0 ≤ GG x y z r A' B' H' K') : 0 ≤ GG x y z r A B H K := by
  unfold GG at *
  have h1 : B'*K' ≤ B*K := mul_le_mul b k hK (hB.trans b)
  have h2 : A'*K' ≤ A*K := mul_le_mul a k hK (hA.trans a)
  have h3 : A'*H' ≤ A*H := mul_le_mul a h hH (hA.trans a)
  have e1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ z-y+x by linarith)
  have e2 := mul_le_mul_of_nonneg_right (add_le_add b h2) (show 0 ≤ y-x by linarith)
  have e3 := mul_le_mul_of_nonneg_right h3 hx
  linarith

lemma small {z q r : ℝ} (hz : 0 < z) (hq : 0 ≤ q) (h : q ≤ r) : 0 ≤ r - 3*z + 4*(z/(z+q)*z) := by
  have h1 : 0 < z + q := by linarith
  have : q - 3*z + 4*(z/(z+q)*z) = (q-z)^2/(z+q) := by field_simp; ring
  have : 0 ≤ (q-z)^2/(z+q) := by positivity
  linarith

theorem core {x y z p q r : ℝ} (hz : 0 < z) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : q*(y+p) ≤ z*(r-p-q)) : 0 ≤ GG x y z r ((y+p)/(r+y-q)) (z/(z+q)) ((x+q)/(r+x-p)) (z/(z+p)) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hr : 0 ≤ r - p - q := by
    by_contra hn
    have : z*(r-p-q) < 0 := mul_neg_of_pos_of_neg hz (by linarith)
    have : 0 ≤ q*(y+p) := by positivity
    linarith
  rcases (add_nonneg hy hp).eq_or_lt with h0 | h0
  · have hy0 : y = 0 := by linarith
    have hp0 : p = 0 := by linarith
    have hx0 : x = 0 := by linarith
    subst hy0; subst hp0; subst hx0
    have := small hz hq (show q ≤ r by linarith)
    unfold GG
    rw [show z/(z+0) = 1 by rw [add_zero]; exact div_self hz.ne']
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = (r-p-q)/(y+p) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hrw : r = p + q + w*(y+p) := by rw [hw]; field_simp; ring
  obtain ⟨s, hs⟩ : ∃ s, s = q/z := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = p/z := ⟨_, rfl⟩
  have hqs : q = s*z := by rw [hs]; field_simp
  have hpm : p = m*z := by rw [hm]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hsw : s ≤ w := by
    rw [hs, hw, div_le_div_iff₀ hz h0]; linarith
  have eA : (y+p)/(r+y-q) = 1/(1+w) := by
    rw [show r+y-q = (1+w)*(y+p) by rw [hrw]; ring]; field_simp
  have eB : z/(z+q) = 1/(1+s) := by rw [hqs]; field_simp
  have eK : z/(z+p) = 1/(1+m) := by rw [hpm]; field_simp
  have eD : r+x-p = x+s*z+w*(y+m*z) := by rw [hrw, hqs, hpm]; ring
  rw [eA, eB, eK, eD]
  have hD : 0 ≤ x+s*z+w*(y+m*z) := by positivity
  rcases hD.eq_or_lt with hD0 | hD0
  · have a1 : 0 ≤ s*z := by positivity
    have a2 : 0 ≤ w*(y+m*z) := by positivity
    have hx0 : x = 0 := by linarith
    have hs0' : s = 0 := by
      have : s*z = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hz.ne'
    have hw0' : w = 0 := by
      have : w*(y+p) = 0 := by rw [hpm]; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h h0.ne'
    have hrp : r = p := by rw [hrw, hqs, hs0', hw0']; ring
    have := small hz hp hrp.ge
    rw [eK] at this
    unfold GG
    rw [hx0, hs0', hw0']
    have h5 : 0 ≤ 1/(1+m) := by positivity
    norm_num
    norm_num at this
    linarith
  · have key := NN_nonneg (R := 1) (q := s) (w := w) (U := m*(1+s)) (X := x) (J := y-x) (K := z-y) zero_le_one hs0 hsw (by positivity) hx (by linarith) (by linarith)
    have e : GG x y z r (1/(1+w)) (1/(1+s)) ((x+q)/(x+s*z+w*(y+m*z))) (1/(1+m)) =
        z*NN 1 s w (m*(1+s)) x (y-x) (z-y) / ((1+s)*((1+s)*(1+m))*(1+w)*z*((1+s)*(x+s*z+w*(y+m*z)))) := by
      obtain ⟨D, hDe⟩ : ∃ D, D = x+s*z+w*(y+m*z) := ⟨_, rfl⟩
      rw [← hDe] at hD0 ⊢
      rw [hrw, hqs, hpm]
      have h1 : (1+w) ≠ 0 := by positivity
      have h2 : (1+s) ≠ 0 := by positivity
      have h3 : (1+m) ≠ 0 := by positivity
      have h4 := hD0.ne'
      unfold GG
      field_simp
      rw [hDe]
      unfold NN
      ring
    rw [e]
    positivity

/-- the scalar inequality with the two rows of (4), each either with its middle point or with the chord -/
theorem scalar {x y z r u v A B H K : ℝ} (hz : 0 < z) (hr : 0 < r) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hu : 0 ≤ u) (hur : u ≤ r)
    (hv : 0 ≤ v) (hvr : v ≤ r)
    (h0 : (v*(y+u) ≤ z*(r-u-v) ∧ A = (y+u)/(r+y-v) ∧ B = z/(z+v)) ∨ (z*(r-u-v) ≤ v*(y+u) ∧ A = (y+u+z)/(r+y+z) ∧ B = (y+u+z)/(r+y+z)))
    (h1 : (u*(x+v) ≤ z*(r-u-v) ∧ H = (x+v)/(r+x-u) ∧ K = z/(z+u)) ∨ (z*(r-u-v) ≤ u*(x+v) ∧ H = (x+v+z)/(r+x+z) ∧ K = (x+v+z)/(r+x+z))) :
    0 ≤ GG x y z r A B H K := by
  have hy : 0 ≤ y := hx.trans hxy
  -- facts on one row, written for `(a, s, t)`: `s` is the reduced parameter of the other row
  have mid : ∀ a t p : ℝ, 0 ≤ a → 0 ≤ t → 0 ≤ p → t ≤ r → p*(z+a+t) = z*(r-t) → (a+t)/(r+a-p) ≤ (a+t+z)/(r+a+z) := by
    intro a t p ha ht hp htr e
    rcases (add_nonneg ha ht).eq_or_lt with h | h
    · rw [← h, zero_div]; positivity
    · have : (r+a-p)*(z+a+t) = (a+t)*(r+a+z) := by linear_combination (-1:ℝ)*e
      have h2 : 0 < r+a-p := by
        by_contra hn
        have : (r+a-p)*(z+a+t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have : 0 < (a+t)*(r+a+z) := by positivity
        linarith
      rw [div_le_div_iff₀ h2 (by positivity)]
      linarith
  have last : ∀ a t p : ℝ, 0 ≤ a → 0 ≤ t → 0 ≤ p → p*(z+a+t) = z*(r-t) → z/(z+p) = (a+t+z)/(r+a+z) := by
    intro a t p ha ht hp e
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-1:ℝ)*e
  have mono : ∀ a t t' : ℝ, t ≤ t' → 0 ≤ a → (a+t+z)/(r+a+z) ≤ (a+t'+z)/(r+a+z) := by
    intro a t t' h ha; gcongr
  have nnd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ a/b := fun a b ha hb => div_nonneg ha hb
  rcases h0 with ⟨c0, eA, eB⟩ | ⟨c0, eA, eB⟩
  · rcases h1 with ⟨c1, eH, eK⟩ | ⟨c1, eH, eK⟩
    · rw [eA, eB, eH, eK]; exact core hz hx hxy hyz hu hv c0
    · obtain ⟨p, hp⟩ : ∃ p, p = z*(r-v)/(z+x+v) := ⟨_, rfl⟩
      have hp0 : 0 ≤ p := by rw [hp]; exact div_nonneg (mul_nonneg hz.le (by linarith)) (by positivity)
      have ep : p*(z+x+v) = z*(r-v) := by rw [hp]; field_simp
      have hpu : p ≤ u := by rw [hp, div_le_iff₀ (by positivity)]; linarith
      have c : v*(y+p) ≤ z*(r-p-v) := by
        have := mul_le_mul_of_nonneg_left hpu hv
        have := mul_le_mul_of_nonneg_left hpu hz.le
        linarith
      refine GG_mono hx hxy hyz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (core hz hx hxy hyz hp0 hv c)
      · exact nnd _ _ (by linarith) (by linarith)
      · positivity
      · exact nnd _ _ (by linarith) (by linarith)
      · positivity
      · rw [eA]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      · rw [eB]
      · rw [eH]; exact mid x v p hx hv hp0 hvr ep
      · rw [eK]; exact (last x v p hx hv hp0 ep).le
  · obtain ⟨q, hq⟩ : ∃ q, q = z*(r-u)/(z+y+u) := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (mul_nonneg hz.le (by linarith)) (by positivity)
    have eq : q*(z+y+u) = z*(r-u) := by rw [hq]; field_simp
    have hqv : q ≤ v := by rw [hq, div_le_iff₀ (by positivity)]; linarith
    have hqr : q ≤ r := hqv.trans hvr
    have cu : q*(y+u) = z*(r-u-q) := by linarith
    rcases le_total (u*(x+q)) (z*(r-u-q)) with c2 | c2
    · refine GG_mono hx hxy hyz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (core hz hx hxy hyz hu hq0 cu.le)
      · exact nnd _ _ (by linarith) (by linarith)
      · positivity
      · exact nnd _ _ (by linarith) (by linarith)
      · positivity
      · rw [eA]; exact mid y u q hy hu hq0 hur eq
      · rw [eB]; exact (last y u q hy hu hq0 eq).le
      · rcases h1 with ⟨c1, eH, eK⟩ | ⟨c1, eH, eK⟩
        · rw [eH]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        · rw [eH]
          refine le_trans ?_ (mono x q v hqv hx)
          rcases (show 0 ≤ r+x-u by linarith).eq_or_lt with h | h
          · rw [← h, div_zero]; positivity
          · rw [div_le_div_iff₀ h (by positivity)]; linarith
      · rcases h1 with ⟨c1, eH, eK⟩ | ⟨c1, eH, eK⟩
        · rw [eK]
        · rw [eK, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · obtain ⟨p, hp⟩ : ∃ p, p = z*(r-q)/(z+x+q) := ⟨_, rfl⟩
      have hp0 : 0 ≤ p := by rw [hp]; exact div_nonneg (mul_nonneg hz.le (by linarith)) (by positivity)
      have ep : p*(z+x+q) = z*(r-q) := by rw [hp]; field_simp
      have hpu : p ≤ u := by rw [hp, div_le_iff₀ (by positivity)]; linarith
      have c : q*(y+p) ≤ z*(r-p-q) := by
        have := mul_le_mul_of_nonneg_left hpu hq0
        have := mul_le_mul_of_nonneg_left hpu hz.le
        linarith
      refine GG_mono hx hxy hyz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (core hz hx hxy hyz hp0 hq0 c)
      · exact nnd _ _ (by linarith) (by linarith)
      · positivity
      · exact nnd _ _ (by linarith) (by linarith)
      · positivity
      · rw [eA]; exact (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans (mid y u q hy hu hq0 hur eq)
      · rw [eB]; exact (last y u q hy hu hq0 eq).le
      · rcases h1 with ⟨c1, eH, eK⟩ | ⟨c1, eH, eK⟩
        · rw [eH]
          rcases (add_nonneg hx hq0).eq_or_lt with h | h
          · rw [← h, zero_div]; exact nnd _ _ (by linarith) (by linarith)
          · refine (mid x q p hx hq0 hp0 hqr ep).trans ?_
            have h3 : 0 < r+x-u := by
              rcases (show 0 ≤ r+x-u by linarith).eq_or_lt with h4 | h4
              · exfalso
                have hx0 : x = 0 := by linarith
                have hur' : u = r := by linarith
                rw [hx0, hur'] at c1
                have hvp : 0 < v := by linarith
                have : 0 < r*(0+v) := by positivity
                have : z*(r-r-v) < 0 := by
                  have : 0 < z*v := by positivity
                  linarith
                linarith
              · exact h4
            rw [div_le_div_iff₀ (by positivity) h3]
            have : (x+q)*(r+x+z) ≤ (x+v)*(r+x+z) := by gcongr
            linarith
        · rw [eH]; exact (mid x q p hx hq0 hp0 hqr ep).trans (mono x q v hqv hx)
      · rw [last x q p hx hq0 hp0 ep]
        refine (mono x q v hqv hx).trans ?_
        rcases h1 with ⟨c1, eH, eK⟩ | ⟨c1, eH, eK⟩
        · rw [eK, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        · rw [eK]
end ThreeOffers
