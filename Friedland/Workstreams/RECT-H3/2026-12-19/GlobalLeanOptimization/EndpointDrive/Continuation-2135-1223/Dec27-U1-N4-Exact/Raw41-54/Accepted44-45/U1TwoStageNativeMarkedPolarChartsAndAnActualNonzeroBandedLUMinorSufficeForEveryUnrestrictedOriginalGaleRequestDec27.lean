import U1OriginalGaleBankHasNoRawInfinityWitnessExceptTheTrueKernelOfTheExplicitMarkedPhysicalRowMapDec27
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
open Matrix RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26
open scoped Matrix BigOperators
section
variable {K:Type*}[Field K]
/-- A rectangular elimination chart: pivot-row left inverses plus the
actual free columns control *all* physical coordinates, not only rank. -/
theorem a_true_free_coordinate_chart_recovers_every_actual_zero_of_the_original_matrix_dec27
 {n m f:ℕ}(D:Matrix (Fin n) (Fin m) K)(A:Matrix (Fin m) (Fin n) K)
 (Q:Matrix (Fin n) (Fin f) K)(J:Matrix (Fin f) (Fin n) K)
 (chart:D*A+Q*J=1)(x:Fin n→K)(z:A.mulVec x=0):x=Q.mulVec (J.mulVec x):=by
 have h:=congrArg (fun C:Matrix (Fin n) (Fin n) K=>C.mulVec x) chart
 simp only [Matrix.add_mulVec,←Matrix.mulVec_mulVec,z,Matrix.mulVec_zero,zero_add,Matrix.one_mulVec] at h
 exact h.symm
/-- The only rank test required for the surviving inter-owner equations is
the selected *square* interval-LU minor, even when the true receiver map
has extra rows. Callers keep native owners/fields/the original marks. -/
theorem an_actual_selected_square_LU_joint_chart_gives_direct_at_arbitrary_original_finite_marks_dec27
 {a b r n k N:ℕ}(e:Fin n↪Fin r)(g:Fin k→Fin n→K)(x:Fin r→Fin a→K)(y:Fin r→Fin b→K)
 (encode:(∀i,both x y (e i))→ₗ[K](Fin N→K))(co:Function.Injective encode)
 (sample:(Fin k→full x y)→ₗ[K](Fin N→K))
 (lo hi:Matrix (Fin N) (Fin N) K)(lt:lo.IsLowerTriangular)(ut:hi.IsUpperTriangular)
 (ld:∀i,lo i i≠0)(ud:∀i,hi i i≠0)
 (rows:∀v,sample ((LinearMap.pi fun z=>trueOriginalPhysicalGaleRowAtEachFixedIndex e x y (g z)) v)=(lo*hi).mulVec (encode v)):
 RawFieldDirect2135 e g x y:=by
 apply (original_marked_raw_Gale_is_iff_joint_injectivity_on_the_original_polar_spaces_dec27 e g x y).mpr
 have L:lo.det≠0:=by rw[Matrix.det_of_isLowerTriangular lo lt]; exact Finset.prod_ne_zero_iff.mpr fun i _=>ld i
 have H:hi.det≠0:=by rw[Matrix.det_of_isUpperTriangular ut]; exact Finset.prod_ne_zero_iff.mpr fun i _=>ud i
 have unit:IsUnit (lo*hi):=(Matrix.isUnit_iff_isUnit_det (lo*hi)).mpr (isUnit_iff_ne_zero.mpr (by simpa only [Matrix.det_mul] using mul_ne_zero L H))
 intro u v eql
 apply co
 apply Matrix.mulVec_injective_of_isUnit unit
 simpa only [rows] using congrArg sample eql
#print axioms a_true_free_coordinate_chart_recovers_every_actual_zero_of_the_original_matrix_dec27
#print axioms an_actual_selected_square_LU_joint_chart_gives_direct_at_arbitrary_original_finite_marks_dec27
end
end RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
