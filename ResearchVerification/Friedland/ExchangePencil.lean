import Mathlib

namespace ResearchVerification

-- Actual 3-slice, two-by-two cross-block certificate from the two triples.
def exchangeCrossMatrix : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0;
   0, 1, 0, 0, 0, 0, 0, 0, 9, 0, 1, 0;
   0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1;
   0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 1;
   0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0;
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
   0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 1;
   0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1;
   0, 0, 0, 0, 1, 0, 9, 0, 0, 0, 5, 0;
   0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 0;
   0, 0, 0, 0, 1, 0, 0, 9, 0, 0, 0, 5;
   0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 5]

def exchangeCrossAdjugate : Matrix (Fin 12) (Fin 12) ℤ :=
  !![378, 0, 0, 0, -1134, 756, 0, 0, 0, 0, 0, 0;
   0, 378, 7128, -378, -21384, 14256, 0, 0, 4752, -3402, -4752, 3402;
   0, 0, -18, 0, -324, -36, 378, 0, 72, 0, -72, 0;
   0, 0, 162, 0, -486, -54, 0, 378, 108, 0, -108, 0;
   0, 0, 0, 0, -1701, -189, 0, 0, 378, 0, 0, 0;
   0, 0, 792, -42, -2376, -264, 0, 0, 528, 0, -528, 378;
   0, 0, 0, 0, 189, -189, 0, 0, 0, 0, 0, 0;
   0, 0, 90, 0, -81, -9, 0, 0, 18, 0, -18, 0;
   0, 0, -792, 42, 2376, -1626, 0, 0, -528, 378, 528, -378;
   0, 0, 18, 42, -54, -6, 0, 0, 12, 0, -12, 0;
   0, 0, 0, 0, 0, 378, 0, 0, 0, 0, 0, 0;
   0, 0, -162, 0, 486, 54, 0, 0, -108, 0, 108, 0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exchangeCrossCertificate :
    exchangeCrossMatrix * exchangeCrossAdjugate =
      (378 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  decide

-- The symmetric row after removing the alternating pivot columns.
theorem exchangeSchurSym {K U V W Z : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (S₀ S₂ : U →ₗ[K] V) (B : Z →ₗ[K] V)
    (C : U →ₗ[K] W) (Q : W →ₗ[K] Z) (u : U) (z : Z) (t : K) :
    S₀ u + t ^ 2 • S₂ u + t • B (z - t • Q (C u)) =
      S₀ u + t ^ 2 • (S₂ u - B (Q (C u))) + t • B z := by
  simp only [map_sub, map_smul, smul_sub, smul_smul, pow_two]
  abel

-- The alternating row after the same substitution.
theorem exchangeSchurAlt {K U W Z : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]
    (C : U →ₗ[K] W) (Q : W →ₗ[K] Z) (D : Z →ₗ[K] W)
    (u : U) (z : Z) (t : K) :
    D (z - t • Q (C u)) + t • C u =
      D z + t • (C u - D (Q (C u))) := by
  simp only [map_sub, map_smul, smul_sub]
  abel

-- Twice the kernel/cokernel identity, avoiding any rounding convention.
theorem exchangeQuotaIdentity (a m r : ℤ) :
    2 * (r * (a + m - 1)) - a * m * (m + 1) =
      (a * m * (m - 1) - 2 * r * (m - 1)) +
      2 * (r * (a + 2*m - 2) - a*m*m) := by
  ring

#print axioms exchangeCrossCertificate
#print axioms exchangeSchurSym
#print axioms exchangeSchurAlt
#print axioms exchangeQuotaIdentity

end ResearchVerification
