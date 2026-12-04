import Mathlib

namespace ResearchVerification

/-- Shift all source exponents by the same amount before quotient/remainder
compression. The evaluation identity is purely arithmetic. -/
theorem circularPacketShift (b H t c : ℕ) :
    b ^ ((t + H - c) % H) * (b ^ H) ^ ((t + H - c) / H) =
      b ^ (t + H - c) := by
  rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- Convert a three-point circular cover into a scale obstruction. -/
theorem circularPacketThree (H g R D : ℕ)
    (hcover : H ≤ 3*g) (hgap : g < R+D) : H < 3*(R+D) := by
  omega

/-- When one source exponent is aligned, only two residues remain. -/
theorem circularPacketTwo (H g R D : ℕ)
    (hcover : H ≤ 2*g) (hgap : g < R+D) : H < 2*(R+D) := by
  omega

/-- Constant-polynomial branch for a proper odd quotient. -/
theorem circularPacketConstant (H n d R D : ℕ)
    (hn : H ≤ n) (hd : 3*d ≤ n) (hg : n < d+R+D) :
    2*H < 3*(R+D) := by
  omega

/-- Fully aligned constant case, where the common scale divides d. -/
theorem circularPacketAlignedConstant (H n d R D : ℕ)
    (hh : H ≤ d) (hd : 3*d ≤ n) (hg : n < d+R+D) : H < R+D := by
  omega

end ResearchVerification

#print axioms ResearchVerification.circularPacketShift
#print axioms ResearchVerification.circularPacketThree
#print axioms ResearchVerification.circularPacketTwo
#print axioms ResearchVerification.circularPacketConstant
#print axioms ResearchVerification.circularPacketAlignedConstant
