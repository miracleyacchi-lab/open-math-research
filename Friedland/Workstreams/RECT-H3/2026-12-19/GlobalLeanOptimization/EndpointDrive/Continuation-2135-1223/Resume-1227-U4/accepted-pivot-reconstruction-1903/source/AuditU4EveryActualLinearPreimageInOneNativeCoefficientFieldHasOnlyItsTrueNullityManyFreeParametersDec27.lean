import U4EveryActualLinearPreimageInOneNativeCoefficientFieldHasOnlyItsTrueNullityManyFreeParametersDec27
namespace RectangularH3.PaperPencil
open Matrix IntermediateField Module
open scoped BigOperators Classical
noncomputable section
theorem audit_v24_true_matrix_equation_reconstructs_every_actual_solution_from_only_nullity_many_new_parameters_dec27
    {K E : Type} [Field K] [Field E] [Algebra K E] {m n : ℕ}
    (P : Finset E) (A : Matrix (Fin m) (Fin n) E)
    (x : Fin n → E) (y : Fin m → E) (solve : A.mulVec x=y)
    (ha : ∀ i j,A i j∈IntermediateField.adjoin K (P:Set E))
    (hy : ∀ i,y i∈IntermediateField.adjoin K (P:Set E)) :
    ∃ Q : Finset E,Q.card≤n-A.rank ∧
      ∀ j,x j∈IntermediateField.adjoin K ((P∪Q : Finset E):Set E) := v24_true_matrix_equation_reconstructs_every_actual_solution_from_only_nullity_many_new_parameters_dec27 P A x y solve ha hy
#print axioms audit_v24_true_matrix_equation_reconstructs_every_actual_solution_from_only_nullity_many_new_parameters_dec27
end
end RectangularH3.PaperPencil
