import Mathlib

/-! The polynomial (7) of the paper and the completion of the square (section 5). -/

set_option linter.all false
namespace ThreeOffers
/-- the polynomial (7) of the paper, `T = X + J + K`, `Y = X + J` -/
def NN (R q w U X J K : ℝ) : ℝ :=
  (((R+q)+U) * (R+w) * ((R*U + q*(R+q) + w*U) * (X+J+K) + w*(R+q)*(X+J) + R*(R+q)*(X - 3*((X+J+K)+(X+J))))
    + 4*R*R*((R+q)*(R+w)*((X+J+K)-J) + (((R+q)+U)*(R+w) + (R+q)*(R+q))*J))
      * ((R+q)*(R*X + q*(X+J+K)) + w*((R+q)*(X+J) + U*(X+J+K)))
    + 4*R*R*(R+q)*(R+q)*((R+q)+U)*(R*X + q*(X+J+K))*X

lemma quad {A C E F β δ P S X J K : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E) (hF : 0 ≤ F) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hP : 0 ≤ P) (hS : 0 ≤ S) (i1 : β^2 ≤ 4*A*C) (i2 : δ^2 ≤ 4*A*E) (i3 : 2*β*δ ≤ 4*A*F) (hX : 0 ≤ X) (hJ : 0 ≤ J) (hK : 0 ≤ K) :
    0 ≤ A*X^2 + (P-β)*(X*J) + C*J^2 + (S-δ)*(X*K) + E*K^2 + F*(J*K) := by
  have h1 : 0 ≤ P*(X*J) := by positivity
  have h2 : 0 ≤ S*(X*K) := by positivity
  suffices h : 0 ≤ A*X^2 - β*(X*J) + C*J^2 - δ*(X*K) + E*K^2 + F*(J*K) by nlinarith
  rcases hA.eq_or_lt with h0 | h0
  · rw [← h0] at i1 i2
    have b0 : β = 0 := by nlinarith
    have d0 : δ = 0 := by nlinarith
    rw [b0, d0, ← h0]
    have := mul_nonneg hC (sq_nonneg J); have := mul_nonneg hE (sq_nonneg K); have := mul_nonneg hF (mul_nonneg hJ hK)
    linarith
  · have h3 := mul_nonneg (sub_nonneg.2 i1) (sq_nonneg J)
    have h4 := mul_nonneg (sub_nonneg.2 i2) (sq_nonneg K)
    have h5 := mul_nonneg (sub_nonneg.2 i3) (mul_nonneg hJ hK)
    have h6 := sq_nonneg (2*A*X - β*J - δ*K)
    have : 0 ≤ 4*A*(A*X^2 - β*(X*J) + C*J^2 - δ*(X*K) + E*K^2 + F*(J*K)) := by nlinarith
    by_contra hn
    have : 4*A*(A*X^2 - β*(X*J) + C*J^2 - δ*(X*K) + E*K^2 + F*(J*K)) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
end ThreeOffers
