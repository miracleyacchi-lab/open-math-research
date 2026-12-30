import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/- Exact numerator identity for the actual V.4 quotient frame chart.
   No differential oracle is required. Source candidate until strict/K. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K I N J : Type*} [CommRing K] [Fintype N]

/-- The second-order remainder of the genuine affine-by-quadratic product. -/
theorem affine_mul_quad (t : K) (A B : Matrix I N K) (C D E : Matrix N J K) :
    (A+t•B)*(C+t•D+t^2•E) = A*C + t•(A*D+B*C) + t^2•(A*E+B*D+t•(B*E)) := by
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_smul,pow_two,mul_assoc]
  abel

section Frame
variable [DecidableEq N]

/-- If an actual moving frame is quadratic and its output columns encode the
    correct first-order quotient equations, the adjugate numerator has the
    exact prescribed record value and slope, modulo the displayed t²
    remainder. This is an identity over ANY commutative ring, to be applied
    to univariate polynomials with t=X. -/
theorem rational_frame_numerator_remainder
    (t : K) (M0 M1 M2 : Matrix N N K) (F0 G : Matrix I N K)
    (P0 P1 P2 : Matrix N J K) :
    let M := M0+t•M1+t^2•M2
    let H := F0*M0+t•(G*M0+F0*M1)
    let P := P0+t•P1+t^2•P2
    ∃ C : Matrix I J K,
      H*M.adjugate*P = M.det • (F0*P0+t•(F0*P1+G*P0)) + t^2•C := by
  dsimp only
  let M := M0+t•M1+t^2•M2
  let H := F0*M0+t•(G*M0+F0*M1)
  let P := P0+t•P1+t^2•P2
  let RA := F0*M2+G*M1+t•(G*M2)
  let RP := F0*P2+G*P1+t•(G*P2)
  let S := F0*P0+t•(F0*P1+G*P0)
  have hm : (F0+t•G)*M=H+t^2•RA := by
    simpa only [M,H,RA,add_comm] using affine_mul_quad t F0 G M0 M1 M2
  have hp : (F0+t•G)*P=S+t^2•RP := affine_mul_quad t F0 G P0 P1 P2
  change ∃ C : Matrix I J K, H*M.adjugate*P=M.det•S+t^2•C
  refine ⟨M.det•RP-RA*M.adjugate*P,?_⟩
  have hh : H=(F0+t•G)*M-t^2•RA := by rw [hm]; abel
  calc
    H*M.adjugate*P = ((F0+t•G)*M*M.adjugate)*P - t^2•(RA*M.adjugate*P) := by
      rw [hh]
      simp only [Matrix.sub_mul,Matrix.smul_mul]
    _ = M.det•((F0+t•G)*P) - t^2•(RA*M.adjugate*P) := by
      rw [Matrix.mul_assoc (F0+t•G) M M.adjugate,Matrix.mul_adjugate]
      simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
    _ = M.det•S+t^2•(M.det•RP-RA*M.adjugate*P) := by
      rw [hp]
      simp only [smul_add,smul_sub,smul_smul,mul_comm M.det (t^2)]
      abel

end Frame

#print axioms affine_mul_quad
#print axioms rational_frame_numerator_remainder
end RectangularH3.FBOriginalV24
