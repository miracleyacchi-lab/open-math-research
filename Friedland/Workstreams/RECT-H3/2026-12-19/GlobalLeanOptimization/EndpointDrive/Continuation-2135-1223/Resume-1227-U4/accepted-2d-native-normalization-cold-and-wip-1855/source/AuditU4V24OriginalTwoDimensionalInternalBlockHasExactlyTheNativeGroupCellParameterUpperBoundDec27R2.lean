import U4V24OriginalTwoDimensionalInternalBlockHasExactlyTheNativeGroupCellParameterUpperBoundDec27R2
open RectangularH3.PaperPencil.V24TwoInternalDec27
open Module
example {K:Type}[Field K][CharZero K]{g:ℕ}{sz:Fin g→ℕ}{m n:ℕ}
 (F:Tensor K g sz m n)(hF:OwnerConditions F)(h : readFree F=0):F=0 :=
 true_owner_cell_read_injective_dec27 F hF h
example (K:Type)[Field K][CharZero K](g:ℕ)(sz:Fin g→ℕ)(m n:ℕ):
 finrank K (OwnerSpace K g sz m n)≤
 2*m*n+(∑ j,sz j)*n+m*(∑ j,sz j)+∑ j,sz j*(sz j-1) :=
 original_two_dimensional_internal_owner_space_has_the_true_group_cell_dimension_upper_bound_dec27 K g sz m n
#print axioms true_owner_cell_read_injective_dec27
#print axioms true_all_free_cells_count_dec27
#print axioms original_two_dimensional_internal_owner_space_has_the_true_group_cell_dimension_upper_bound_dec27
