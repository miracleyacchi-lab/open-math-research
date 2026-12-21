import X2QuarticChainSystem0245
import Mathlib.Algebra.Module.Torsion.Free

namespace RectangularH3.X2

variable {k V E : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [AddCommGroup E] [Module k E]

/-- The gauge in §8.41 uses the true sequence of interval starts
X_j. Set Z_j=η^{-j}X_j (indices start at zero); the same η then
multiplies every single connecting observation NT. -/
theorem quartic_eta_join_0245 {q : ℕ} (len : Fin (q+1) → ℕ)
    (D T : V →ₗ[k] V) (N : V →ₗ[k] E) (Z : Fin (q+1) → V)
    (η : k) (hη : η ≠ 0) (j : Fin q) :
    N (Z j.succ) = N (T ((D : V → V)^[len j.castSucc] (Z j.castSucc))) ↔
    η^(j.val+1) • N (Z j.succ) =
      η • (η^j.val • N (T ((D : V → V)^[len j.castSucc] (Z j.castSucc)))) := by
  rw [smul_smul, ← pow_succ', smul_right_inj (pow_ne_zero _ hη)]

theorem quartic_eta_terminal_0245 {q : ℕ} (len : Fin (q+1) → ℕ)
    (D T : V →ₗ[k] V) (N : V →ₗ[k] E) (Z : Fin (q+1) → V)
    (η : k) (hη : η ≠ 0) :
    N (T ((D : V → V)^[len (Fin.last q)] (Z (Fin.last q)))) = 0 ↔
    η • (η^q • N (T ((D : V → V)^[len (Fin.last q)] (Z (Fin.last q))))) = 0 := by
  rw [smul_smul, ← pow_succ', smul_eq_zero_iff_right (pow_ne_zero _ hη)]

#print axioms quartic_eta_join_0245
#print axioms quartic_eta_terminal_0245
end RectangularH3.X2
