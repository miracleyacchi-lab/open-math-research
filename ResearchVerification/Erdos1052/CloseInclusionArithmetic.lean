import Mathlib

namespace ResearchVerification.Erdos1052

/-- Two integer roots strictly larger than B cannot fit below B²+1. -/
theorem closeInclusion_two_large_roots (B p q : ℤ)
    (hB : 1 ≤ B) (hp : B < p) (hq : B < q)
    (h : p*q ≤ B^2+1) : False := by
  have hp' : B+1 ≤ p := by omega
  have hq' : B+1 ≤ q := by omega
  have hh : (B+1)*(B+1) ≤ p*q :=
    mul_le_mul hp' hq' (by omega) (by omega)
  nlinarith

/-- One block of the forced affine word advances the source index by two. -/
theorem closeInclusion_block_identity (x u : ℤ) :
    (x+1)*(x^2*u-(x-1)) = x^2*((x+1)*u-1)+1 := by ring

/-- Among three consecutive odd indices one is a multiple of three. -/
theorem closeInclusion_three_residues (s : ℕ) :
    s % 3 = 0 ∨ (s+2) % 3 = 0 ∨ (s+4) % 3 = 0 := by omega

#print axioms closeInclusion_two_large_roots
#print axioms closeInclusion_block_identity
#print axioms closeInclusion_three_residues

end ResearchVerification.Erdos1052
