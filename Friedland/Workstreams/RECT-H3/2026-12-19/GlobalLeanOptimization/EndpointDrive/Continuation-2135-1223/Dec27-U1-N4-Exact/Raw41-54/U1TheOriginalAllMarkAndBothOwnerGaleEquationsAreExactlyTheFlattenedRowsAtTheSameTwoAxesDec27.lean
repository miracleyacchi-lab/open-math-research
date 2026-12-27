import U1OriginalGaleBankHasNoRawInfinityWitnessExceptTheTrueKernelOfTheExplicitMarkedPhysicalRowMapDec27
import Mathlib.Data.Matrix.Mul
namespace RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
open Matrix RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26
open scoped BigOperators Matrix
noncomputable section
variable {K:Type*}[Field K]{a b r:ℕ}
def nativeFlat (F:Bank K a b) (v:Fin a × Fin b):K:=F v.2 v.1
def originalSimpleMarkRows (x:Fin r→Fin a→K)(y:Fin r→Fin b→K):Matrix (Fin r) (Fin a × Fin b) K:=
 fun t v=>y t v.2*x t v.1
def originalTwoPolarRows (X:Fin a→K)(Y:Fin b→K):Matrix (Fin b ⊕ Fin a) (Fin a × Fin b) K:=
 fun t v=>match t with
 | .inl j => if v.2=j then X v.1 else 0
 | .inr i => if v.1=i then Y v.2 else 0
/-- No transpose is assumed: the stored physical bank is B(j,i) and
the packed coordinate is (i,j). -/
theorem exact_evaluation_at_all_the_original_product_marks_is_native_matrix_application_dec27
 (x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(F:Bank K a b):
 (originalSimpleMarkRows x y).mulVec (nativeFlat F) = allmarks x y F:=by
 classical
 ext t
 simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,originalSimpleMarkRows,nativeFlat,allmarks,LinearMap.pi_apply,point_apply,Finset.mul_sum,mul_assoc]
 rw[Finset.sum_comm]
theorem exact_two_polar_system_uses_the_transposed_real_bank_entries_not_a_surrogate_dec27
 (X:Fin a→K)(Y:Fin b→K)(F:Bank K a b)(v:Fin b ⊕ Fin a) :
 (originalTwoPolarRows X Y).mulVec (nativeFlat F) v =
 match v with
 | .inl j => leftAt X j F
 | .inr i => rightAt Y i F:=by
 classical
 cases v with
 | inl j => simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,originalTwoPolarRows,nativeFlat,ite_mul]
 | inr i => simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,originalTwoPolarRows,nativeFlat,ite_mul]
theorem the_real_owner_kernel_gives_simultaneous_zero_in_both_explicit_native_matrices_dec27
 (x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(t:Fin r)(F:both x y t):
 (originalSimpleMarkRows x y).mulVec (nativeFlat F.val)=0 ∧
 (originalTwoPolarRows (x t) (y t)).mulVec (nativeFlat F.val)=0 :=by
 constructor
 · rw[exact_evaluation_at_all_the_original_product_marks_is_native_matrix_application_dec27];exact F.property.1
 · funext w
   rw[exact_two_polar_system_uses_the_transposed_real_bank_entries_not_a_surrogate_dec27]
   cases w with
   | inl j => exact congrFun (F.property.2.1 : (LinearMap.pi (fun h=>leftAt (x t) h)) F.val=0) j
   | inr i => exact congrFun (F.property.2.2 : (LinearMap.pi (fun h=>rightAt (y t) h)) F.val=0) i
#print axioms the_real_owner_kernel_gives_simultaneous_zero_in_both_explicit_native_matrices_dec27
end
end RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
