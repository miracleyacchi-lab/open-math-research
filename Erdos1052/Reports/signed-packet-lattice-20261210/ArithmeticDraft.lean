import Mathlib

/- Report-only arithmetic draft; not compiled. -/
namespace ResearchVerification.SignedPacketLatticeDraft

theorem packetIdentity (e r t : ℝ) :
    (1-e+r)*(1+e+t)-1+e^2 =
      (1+e)*r+(1-e)*t+r*t := by
  ring

theorem weightedAMGM (c d x y : ℝ) :
    4*c*d*x*y ≤ (c*x+d*y)^2 := by
  nlinarith [sq_nonneg (c*x-d*y)]

theorem signedMargin : (57/16 : ℚ)^2 < 15 := by
  norm_num

theorem cyclotomicFive (x : ℤ) :
    (x^2-x+1) ∣ x^10-x^5+1 := by
  refine ⟨x^8+x^7-x^5-x^4-x^3+x+1, ?_⟩
  ring

end ResearchVerification.SignedPacketLatticeDraft
