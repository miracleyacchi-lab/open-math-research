import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace RectangularH3.LowDeficit

/-- HIGHER §1: the rank subtraction on one fixed pair configuration.
The lift-rank input is the rank of the P-derivative on the same
tangent domain. The loss bounds the kernel of the flag projection
restricted to that image. Signed arithmetic is deliberate. -/
theorem higher_moving_z_rank_charge
    (ν r w c p pZ dP dZ : ℤ)
    (hP : ν+r*w-c*p ≤ dP)
    (hflag : dP ≤ dZ+p*(pZ-p))
    (hsupport : p=c ∨ p=pZ) :
    ν+r*w-c*pZ ≤ dZ := by
  have he : c*p+p*(pZ-p)=c*pZ := by
    rcases hsupport with h|h
    · rw [h]; ring
    · rw [h]; ring
  omega

#print axioms higher_moving_z_rank_charge
end RectangularH3.LowDeficit
