import EarlyPureNumericPlan101

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- The paper's sender-degree bound ⌈a/n⌉+1, in the natural-number
division expression used by the Hall checker. -/
theorem paper_sender_degree102 {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    ((a+n-1)/n)+1 = (a-1)/n+2 := by
  rw [show a+n-1 = (a-1)+n by omega,Nat.add_div_right _ hn]

/-- No new ordering hypothesis: enumerate all original labels using
their literal sum of owner counts. -/
noncomputable def roster_of_count102 {a r : ℕ} (M : Fin a → ℕ) (hR : (∑ g, M g)=r) :
    (Σ g, Fin (M g)) ≃ Fin r :=
  (Fintype.equivFin _).trans <| finCongr <| by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using hR

/-- The paper's donor kernel width is exactly the width expected by the
pure ladder, proved from the two adjacent owner counts. -/
theorem pure_donor_width102 {a b : ℕ} {J : Type}
    (M : Fin a → ℕ) (d : Fin a → J) (w : J → ℕ)
    (bm : ∀ g, M g ≤ b)
    (full : ∀ g, b ≤ M g+M ((finRotate a).symm g))
    (weights : ∀ i, w (d i) = M i + M (finRotate a i) - b) :
    ∀ i, b-M (finRotate a i) + w (d i) = M i := by
  intro i
  have h := full (finRotate a i)
  rw [(finRotate a).symm_apply_apply] at h
  have hs := bm (finRotate a i)
  rw [weights i]
  omega

#print axioms paper_sender_degree102
#print axioms roster_of_count102
#print axioms pure_donor_width102
end RectangularH3.EarlyTransport46
