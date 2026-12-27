import ThreeOffers.Poly

/-! The seven sign tests of section 5. -/

set_option linter.all false
namespace ThreeOffers
def lin (r : ℤ × ℤ × ℤ × ℤ) : Q3 := (((nc r.1 ⋆ var 3 0) ⊹ (nc r.2.1 ⋆ var 3 1)) ⊹ (nc r.2.2.1 ⋆ var 3 2)) ⊹ nc r.2.2.2
def li (r : ℤ × ℤ × ℤ × ℤ) (a b c d : ℝ) : ℝ := r.1 * a + r.2.1 * b + r.2.2.1 * c + r.2.2.2 * d
lemma ev_lin (r : ℤ × ℤ × ℤ × ℤ) (a b c : ℝ) : ev (fun i => if i = 0 then a else if i = 1 then b else c) 3 (lin r) = li r a b c 1 := by
  unfold lin li nc
  simp only [ev_add, ev_mul, ev_con]
  rw [ev_var 3 0 (by norm_num), ev_var 3 1 (by norm_num), ev_var 3 2 (by norm_num)]
  norm_num
theorem lift (R q w U : ℤ × ℤ × ℤ × ℤ) (h : check (lin R) (lin q) (lin w) (lin U) = true) {a b c d X J K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hX : 0 ≤ X) (hJ : 0 ≤ J) (hK : 0 ≤ K) :
    0 ≤ NN (li R a b c d) (li q a b c d) (li w a b c d) (li U a b c d) X J K := by
  have pos : ∀ t : ℝ, 0 < t → 0 ≤ NN (li R a b c t) (li q a b c t) (li w a b c t) (li U a b c t) X J K := by
    intro t ht
    have h1 := of_check (v := fun i => if i = 0 then a/t else if i = 1 then b/t else c/t)
      (by intro i; split_ifs <;> positivity) _ _ _ _ h hX hJ hK
    simp only [ev_lin] at h1
    have e : ∀ r : ℤ × ℤ × ℤ × ℤ, li r a b c t = t * li r (a/t) (b/t) (c/t) 1 := by
      intro r; unfold li; field_simp
    rw [e R, e q, e w, e U]
    have : ∀ R q w U : ℝ, NN (t*R) (t*q) (t*w) (t*U) X J K = t^6 * NN R q w U X J K := by
      intro R q w U; unfold NN; ring
    rw [this]; positivity
  rcases hd.eq_or_lt with h0 | h0
  · have hcont : Continuous fun t : ℝ => NN (li R a b c t) (li q a b c t) (li w a b c t) (li U a b c t) X J K := by
      unfold NN li; fun_prop
    rw [← h0]
    refine ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using pos t ht
  · exact pos d h0
lemma c1 : check (lin (1,0,0,0)) (lin (1,1,0,0)) (lin (1,1,1,0)) (lin (0,0,0,1)) = true := by decide +kernel
lemma c2 : check (lin (1,1,1,0)) (lin (1,0,0,0)) (lin (1,1,1,1)) (lin (0,1,0,0)) = true := by decide +kernel
lemma c3 : check (lin (1,1,0,0)) (lin (1,0,0,0)) (lin (1,1,1,0)) (lin (0,1,0,1)) = true := by decide +kernel
lemma c4 : check (lin (1,1,1,1)) (lin (1,0,0,0)) (lin (1,1,0,0)) (lin (0,0,1,0)) = true := by decide +kernel
lemma c5 : check (lin (1,1,1,1)) (lin (1,0,0,0)) (lin (1,1,0,1)) (lin (0,1,1,0)) = true := by decide +kernel
lemma c6 : check (lin (1,1,1,1)) (lin (1,0,0,0)) (lin (1,1,0,0)) (lin (0,1,1,2)) = true := by decide +kernel
lemma c7 : check (lin (1,1,1,0)) (lin (1,0,0,0)) (lin (1,1,0,0)) (lin (0,1,2,1)) = true := by decide +kernel

end ThreeOffers
