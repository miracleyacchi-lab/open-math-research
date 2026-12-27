import U2ActualSparse696GlobalFirstForwardCertificateNativeOriginalRows0Through15Dec27ExplicitPackedArgsR2
import U2ActualSparse696GlobalFirstForwardCertificateNativeOriginalRows16Through31Dec27ExplicitPackedArgsR2
import U2ActualSparse696GlobalFirstForwardCertificateNativeOriginalRows32Through47Dec27ExplicitPackedArgsR2
import U2ActualSparse696GlobalFirstForwardCertificateNativeOriginalRows48Through63Dec27ExplicitPackedArgsR2
import U2ActualSparse696GlobalFirstForwardCertificateNativeOriginalRows64Through73Dec27ExplicitPackedArgsR2
import U2EveryActuallyVerifiedLeftRowReductionOnTheOriginalSparseF1009StackProvidesAllAndOnlyTheNeededForwardKernelCoordinatesWithoutASecondFullRankComputationDec27
namespace RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27
open RectangularH3.Packet.G29Packed Matrix
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
theorem the_entire_checked_forward_operation_at_the_actual_696_mark_list_reduces_its_74_by_148_native_sparse_integer_matrix_to_the_literal_pivot_table_dec27:
 nativeMatrix 74 74 actualL74 * nativeMatrix 74 148 actualEval74=nativeMatrix 74 148 trueForwardReduced74:=by
 apply exact_packed_native_words_imply_every_original_entry_of_the_true_f1009_matrix_product_dec27 (W:=trueREvalWord74) (Q:=trueQ74) (by decide)
 · intro i
   by_cases p15:i.val≤15
   · let u:Fin 16:=⟨i.val-0,by omega⟩
     have hi:0+u.val=i.val:=by dsimp [u];omega
     simpa only [hi] using (actual_beforemarked_global_reference_rows_0_through_15_have_the_exact_nocarry_original_right_word_and_physical_product_dec27).1 u
   by_cases p31:i.val≤31
   · let u:Fin 16:=⟨i.val-16,by omega⟩
     have hi:16+u.val=i.val:=by dsimp [u];omega
     simpa only [hi] using (actual_beforemarked_global_reference_rows_16_through_31_have_the_exact_nocarry_original_right_word_and_physical_product_dec27).1 u
   by_cases p47:i.val≤47
   · let u:Fin 16:=⟨i.val-32,by omega⟩
     have hi:32+u.val=i.val:=by dsimp [u];omega
     simpa only [hi] using (actual_beforemarked_global_reference_rows_32_through_47_have_the_exact_nocarry_original_right_word_and_physical_product_dec27).1 u
   by_cases p63:i.val≤63
   · let u:Fin 16:=⟨i.val-48,by omega⟩
     have hi:48+u.val=i.val:=by dsimp [u];omega
     simpa only [hi] using (actual_beforemarked_global_reference_rows_48_through_63_have_the_exact_nocarry_original_right_word_and_physical_product_dec27).1 u
   by_cases p73:i.val≤73
   · let u:Fin 10:=⟨i.val-64,by omega⟩
     have hi:64+u.val=i.val:=by dsimp [u];omega
     simpa only [hi] using (actual_beforemarked_global_reference_rows_64_through_73_have_the_exact_nocarry_original_right_word_and_physical_product_dec27).1 u
   omega
 · intro i
   by_cases p15:i.val≤15
   · let u:Fin 16:=⟨i.val-0,by omega⟩
     have hi:0+u.val=i.val:=by dsimp [u];omega
     simpa only [hi] using (actual_beforemarked_global_reference_rows_0_through_15_have_the_exact_nocarry_original_right_word_and_physical_product_dec27).2 u
   by_cases p31:i.val≤31
   · let u:Fin 16:=⟨i.val-16,by omega⟩
     have hi:16+u.val=i.val:=by dsimp [u];omega
     simpa only [hi] using (actual_beforemarked_global_reference_rows_16_through_31_have_the_exact_nocarry_original_right_word_and_physical_product_dec27).2 u
   by_cases p47:i.val≤47
   · let u:Fin 16:=⟨i.val-32,by omega⟩
     have hi:32+u.val=i.val:=by dsimp [u];omega
     simpa only [hi] using (actual_beforemarked_global_reference_rows_32_through_47_have_the_exact_nocarry_original_right_word_and_physical_product_dec27).2 u
   by_cases p63:i.val≤63
   · let u:Fin 16:=⟨i.val-48,by omega⟩
     have hi:48+u.val=i.val:=by dsimp [u];omega
     simpa only [hi] using (actual_beforemarked_global_reference_rows_48_through_63_have_the_exact_nocarry_original_right_word_and_physical_product_dec27).2 u
   by_cases p73:i.val≤73
   · let u:Fin 10:=⟨i.val-64,by omega⟩
     have hi:64+u.val=i.val:=by dsimp [u];omega
     simpa only [hi] using (actual_beforemarked_global_reference_rows_64_through_73_have_the_exact_nocarry_original_right_word_and_physical_product_dec27).2 u
   omega

def originalPivot (i:Fin 74):Fin 148:=⟨i.val,by omega⟩
def originalFree (i:Fin 74):Fin 148:=⟨74+i.val,by omega⟩
def upperKernel74 : Matrix (Fin 74) (Fin 74) (ZMod 1009):=
 (nativeMatrix 148 74 actualFreePlane74).submatrix originalPivot _root_.id
theorem the_verified_74_by_148_global_sparse_physical_kernel_is_parameterized_by_the_vector_of_its_own_74_final_physical_cells_dec27
 (v:Fin 148→ZMod 1009)(heval:nativeMatrix 74 148 actualEval74 *ᵥ v=0):
 v=nativeMatrix 148 74 actualFreePlane74 *ᵥ (fun f=>v (originalFree f)):=by
 classical
 let po:(Fin 74⊕Fin 74)≃Fin 148:=finSumFinEquiv
 have fr:(nativeMatrix 74 148 trueForwardReduced74).submatrix _root_.id po=Matrix.fromCols (1:Matrix (Fin 74)(Fin 74)(ZMod 1009)) (-upperKernel74):=by
  ext i q
  cases q with
  | inl j =>
    have h:∀(i j:Fin 74),res10 trueForwardReduced74[i.val]! j.val=if i=j then 1 else 0:=by decide +kernel
    simp [nativeMatrix,po,Matrix.one_apply,h]
  | inr j =>
    have h:∀(i j:Fin 74),(res10 trueForwardReduced74[i.val]! (74+j.val):ZMod 1009)=-(res10 actualFreePlane74[i.val]! j.val:ZMod 1009):=by decide +kernel
    exact h i j
 obtain ⟨b,piv,free⟩:=GenuineSparsePositive696Dec27.every_verified_original_reduced_row_identity_forces_the_literal_kernel_vector_to_be_the_pivot_chart_of_its_own_free_source_coordinates_dec27
   (nativeMatrix 74 148 actualEval74) (nativeMatrix 74 74 actualL74) upperKernel74 po (by rw [the_entire_checked_forward_operation_at_the_actual_696_mark_list_reduces_its_74_by_148_native_sparse_integer_matrix_to_the_literal_pivot_table_dec27];exact fr) v heval
 have same:b=fun j=>v (originalFree j):=funext (fun j=>(free j).symm)
 subst b
 funext q
 obtain ⟨a,rfl⟩:=po.surjective q
 cases a with
 | inl i=>exact piv i
 | inr i=>
   change v (originalFree i)=∑j:Fin 74,nativeMatrix 148 74 actualFreePlane74 (originalFree i) j*v (originalFree j)
   simpa only [originalFree,the_scalar_input_global_beforemarked_74_by_148_reference_has_literal_identity_free_columns_dec27,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
end RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27
