import ThreeOffers.Certificate

/-! The seven regions cover the domain (section 4). -/

set_option linter.all false
namespace ThreeOffers
/-- the polynomial is nonnegative on the whole domain -/
theorem NN_nonneg {R q w U X J K : ℝ} (hR : 0 ≤ R) (hq : 0 ≤ q) (hw : q ≤ w) (hU : 0 ≤ U) (hX : 0 ≤ X) (hJ : 0 ≤ J) (hK : 0 ≤ K) :
    0 ≤ NN R q w U X J K := by
  have go : ∀ (r1 r2 r3 r4 : ℤ × ℤ × ℤ × ℤ), check (lin r1) (lin r2) (lin r3) (lin r4) = true → ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      R = li r1 a b c d → q = li r2 a b c d → w = li r3 a b c d → U = li r4 a b c d → 0 ≤ NN R q w U X J K := by
    intro r1 r2 r3 r4 h a b c d ha hb hc hd e1 e2 e3 e4
    rw [e1, e2, e3, e4]; exact lift r1 r2 r3 r4 h ha hb hc hd hX hJ hK
  rcases le_total R q with h | h
  · exact go _ _ _ _ c1 R (q-R) (w-q) U hR (by linarith) (by linarith) hU (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring)
  rcases le_total R w with h1 | h1
  · rcases le_total U (R-q) with h2 | h2
    · exact go _ _ _ _ c2 q U (R-q-U) (w-R) hq hU (by linarith) (by linarith) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring)
    · exact go _ _ _ _ c3 q (R-q) (w-R) (U-(R-q)) hq (by linarith) (by linarith) (by linarith) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring)
  · rcases le_total U (R-w) with h2 | h2
    · exact go _ _ _ _ c4 q (w-q) U (R-w-U) hq (by linarith) hU (by linarith) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring)
    rcases le_total U (R-q) with h3 | h3
    · exact go _ _ _ _ c5 q (U-(R-w)) (R-w) (w-q-(U-(R-w))) hq (by linarith) (by linarith) (by linarith) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring)
    rcases le_total U (R-w+(R-q)) with h4 | h4
    · exact go _ _ _ _ c6 q (w-q) (R-w-(U-(R-q))) (U-(R-q)) hq (by linarith) (by linarith) (by linarith) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring)
    · exact go _ _ _ _ c7 q (w-q) (R-w) (U-(R-w)-(R-q)) hq (by linarith) (by linarith) (by linarith) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring) (by unfold li; push_cast; ring)
end ThreeOffers
