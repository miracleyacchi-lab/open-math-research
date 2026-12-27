import U4ActualTwoDimensionalOriginalOwnerNormalizesOneExactNonzeroFreeCellForTrueSharedProjectiveParameterCountDec27
namespace RectangularH3.PaperPencil.V24TwoInternalDec27
open IntermediateField
example {K E:Type}[Field K][Field E][Algebra K E][CharZero E]
  {g:ℕ}{sz:Fin g→ℕ}{m n:ℕ}
  (F:Tensor E g sz m n)(hF:OwnerConditions F)(nz:F≠0):
  ∃ α:E,α≠0 ∧ ∃ P:Finset E,
    P.card+1≤Fintype.card (Free g sz m n) ∧
    OwnerConditions (fun i j k=>F i j k/α) ∧
    ∀ q:Free g sz m n,readFree (fun i j k=>F i j k/α) q∈IntermediateField.adjoin K (P:Set E) :=
  actual_two_dimensional_owner_form_has_a_nonzero_free_cell_and_normalized_native_free_minus_one_parameters_dec27 F hF nz
#print axioms actual_two_dimensional_owner_form_has_a_nonzero_free_cell_and_normalized_native_free_minus_one_parameters_dec27
end RectangularH3.PaperPencil.V24TwoInternalDec27
