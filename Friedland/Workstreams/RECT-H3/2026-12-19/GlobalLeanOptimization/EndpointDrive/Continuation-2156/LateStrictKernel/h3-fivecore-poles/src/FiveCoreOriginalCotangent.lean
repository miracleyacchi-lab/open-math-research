import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix LinearMap
open scoped BigOperators

def rowMap {a b h : ℕ} (P : Matrix (Fin h) (Fin a × Fin b) ℂ) (i : Fin a) :
    Matrix (Fin h) (Fin b) ℂ := fun k j => P k (i,j)

def stackRows {a b h : ℕ} (T : Fin a → Matrix (Fin b) (Fin h) ℂ) :
    Matrix (Fin a × Fin b) (Fin h) ℂ := fun (i,j) k => T i j k

/-- POLES §1: the selected Grassmannian trace pairing on row variation,
with zeroes in omitted rows, is the single physical quotient pairing. -/
theorem original_trace_pairing {a b h : ℕ}
    (Pdot : Matrix (Fin h) (Fin a × Fin b) ℂ)
    (T : Fin a → Matrix (Fin b) (Fin h) ℂ) :
    Matrix.trace (Pdot * stackRows T) =
      ∑ i, Matrix.trace (T i * rowMap Pdot i) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    stackRows,rowMap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- A simultaneous quotient-basis change by S acts as SΦ on the literal
derivative. Its annihilation forces precisely ΦT=0, not a componentwise
surrogate and not independent coordinate changes for different rows. -/
theorem quotient_basis_motion_forces_kernel {a b h : ℕ}
    (P : Matrix (Fin h) (Fin a × Fin b) ℂ)
    (T : Fin a → Matrix (Fin b) (Fin h) ℂ)
    (hBasis : ∀ S : Matrix (Fin h) (Fin h) ℂ,
      ∑ i, Matrix.trace (T i * rowMap (S*P) i) = 0) :
    P * stackRows T = 0 := by
  apply Matrix.ext_iff_trace_mul_left.2
  intro S
  rw [← Matrix.mul_assoc, original_trace_pairing, hBasis, Matrix.mul_zero, Matrix.trace_zero]

/-- Factor the same T through the literal full radial roster using exact
quotient/kernel equality. The coefficient array is the original β. -/
theorem original_radial_cotangent_factor {a b h r : ℕ}
    (P : Matrix (Fin h) (Fin a × Fin b) ℂ)
    (R : Matrix (Fin a × Fin b) (Fin r) ℂ)
    (T : Fin a → Matrix (Fin b) (Fin h) ℂ)
    (hExact : LinearMap.range R.mulVecLin = LinearMap.ker P.mulVecLin)
    (hKer : P * stackRows T = 0) :
    ∃ β : Matrix (Fin r) (Fin h) ℂ, stackRows T = R * β := by
  have H : ∀ k : Fin h, (stackRows T).col k ∈ LinearMap.range R.mulVecLin := by
    intro k
    rw [hExact]
    apply LinearMap.mem_ker.2
    funext i
    have he := congrFun (congrFun hKer i) k
    exact he
  choose β hβ using H
  refine ⟨fun j k => β k j,?_⟩
  apply Matrix.ext
  intro i k
  exact (congrFun (hβ k) i).symm

#print axioms original_trace_pairing
#print axioms quotient_basis_motion_forces_kernel
#print axioms original_radial_cotangent_factor
end RectangularH3.FiveCorePoles.Cotangent
