import U4OriginalThreeHeadSameProjectiveFreeParameterFieldReturnsToAllOriginalPhysicalCoefficientsDec28
namespace RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
open Matrix IntermediateField
open RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
open RectangularH3.PaperPencil.V24ActualLongEdgeBasisDec28
open RectangularH3.PaperPencil.V24ThreeInternalDec27
open RectangularH3.PaperPencil.V24NativeInternalFrameDec27
open scoped BigOperators Classical
noncomputable section
theorem audit_actual_three_head_nonzero_physical_annihilator_has_all_original_coefficients_in_the_one_true_projective_parameter_field_dec28 : ∀ {K E:Type}[Field K][Field E][Algebra K E]{t m n B C:ℕ}
 (O:Finset E)(x:Fin t→P3 E)(y:Fin t→Ax t m→E)(z:Fin t→Ax t n→E)
 (_xm:∀p d,x p d∈IntermediateField.adjoin K (O:Set E))
 (_ym:∀p i,y p i∈IntermediateField.adjoin K (O:Set E))
 (_zm:∀p j,z p j∈IntermediateField.adjoin K (O:Set E))
 (_nz:∀p,x p 0≠0)(_sep:Function.Injective (fun p=>x p 1/x p 0))
 (_hy:(actualFrame y).det≠0)(_hz:(actualFrame z).det≠0)
 (_bm:m+t=B)(_cn:n+t=C)(F:Forms E t m n)(_live:F≠0)
 (_ok:physicalHeadConditions x y z F), ∃c:E,c≠0 ∧ ∃P:Finset E,P.card+1≤3*B*C-t*(B+C+1) ∧
  ∀d j i,F d j i/c∈IntermediateField.adjoin K ((O∪P:Finset E):Set E) := @actual_three_head_nonzero_physical_annihilator_has_all_original_coefficients_in_the_one_true_projective_parameter_field_dec28
#print axioms audit_actual_three_head_nonzero_physical_annihilator_has_all_original_coefficients_in_the_one_true_projective_parameter_field_dec28
end
end RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
