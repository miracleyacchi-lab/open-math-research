import U2Native696GenuineSender3Original04ForwardRows0Through12Dec27
import U2Native696GenuineSender3Original04ForwardRows13Through25Dec27
import U2Native696GenuineSender3Original04ForwardRows26Through38Dec27
import U2Native696GenuineSender3Original04ForwardRows39Through51Dec27
import U2Native696GenuineSender3Original04ForwardRows52Through64Dec27
import U2Native696GenuineSender3Original04ForwardRows65Through73Dec27
import U2EveryActuallyVerifiedLeftRowReductionOnTheOriginalSparseF1009StackProvidesAllAndOnlyTheNeededForwardKernelCoordinatesWithoutASecondFullRankComputationDec27
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open RectangularH3.Packet.G29Packed RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27 Matrix
open scoped BigOperators
theorem native_696_sender3_unprojected_original04_is_the_checked_entire_forward_matrix_product_dec27:
 nativeMatrix 74 74 sender3real04L*nativeMatrix 74 77 sender3real04A=nativeMatrix 74 77 sender3real04C:=by
 apply exact_packed_native_words_imply_every_original_entry_of_the_true_f1009_matrix_product_dec27 (W:=sender3real04W) (Q:=sender3real04Q) (by decide)
 · intro i
   by_cases b12:i.val≤12
   · let u:Fin 13:=⟨i.val-0,by omega⟩
     have eq:0+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_0_12_dec27.1 u
   by_cases b25:i.val≤25
   · let u:Fin 13:=⟨i.val-13,by omega⟩
     have eq:13+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_13_25_dec27.1 u
   by_cases b38:i.val≤38
   · let u:Fin 13:=⟨i.val-26,by omega⟩
     have eq:26+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_26_38_dec27.1 u
   by_cases b51:i.val≤51
   · let u:Fin 13:=⟨i.val-39,by omega⟩
     have eq:39+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_39_51_dec27.1 u
   by_cases b64:i.val≤64
   · let u:Fin 13:=⟨i.val-52,by omega⟩
     have eq:52+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_52_64_dec27.1 u
   by_cases b73:i.val≤73
   · let u:Fin 9:=⟨i.val-65,by omega⟩
     have eq:65+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_65_73_dec27.1 u
   omega
 · intro i
   by_cases b12:i.val≤12
   · let u:Fin 13:=⟨i.val-0,by omega⟩
     have eq:0+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_0_12_dec27.2 u
   by_cases b25:i.val≤25
   · let u:Fin 13:=⟨i.val-13,by omega⟩
     have eq:13+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_13_25_dec27.2 u
   by_cases b38:i.val≤38
   · let u:Fin 13:=⟨i.val-26,by omega⟩
     have eq:26+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_26_38_dec27.2 u
   by_cases b51:i.val≤51
   · let u:Fin 13:=⟨i.val-39,by omega⟩
     have eq:39+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_39_51_dec27.2 u
   by_cases b64:i.val≤64
   · let u:Fin 13:=⟨i.val-52,by omega⟩
     have eq:52+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_52_64_dec27.2 u
   by_cases b73:i.val≤73
   · let u:Fin 9:=⟨i.val-65,by omega⟩
     have eq:65+u.val=i.val:=by dsimp [u];omega
     simpa only [eq] using native_696_sender3_original04_witness_rows_65_73_dec27.2 u
   omega

theorem at_its_own_696_marks_native_sender_3_has_only_the_three_original_free_kernel_parameters_without_any_assumed_rank_or_supplied_projection_dec27
 (v:Fin 77→K)(zero:unweightedOriginalSenderBlock696 3 *ᵥv=0):
 ∃s:Fin 3→K,v=fullSenderKernelThree696 3 *ᵥs:=by
 classical
 obtain ⟨ev,red⟩:=native696_sender3_has_the_true_74_incoming_owner_row_selections_and_the_genuine_first_74_and_last_3_reduced_blocks_on_its_own_matrix_dec27
 let E:=nativeMatrix 74 77 sender3real04A;let T:=(fullSenderKernelThree696 3).submatrix native04Sender3Pivot id
 let o:(Fin 74⊕Fin 3)≃Fin 77:=finSumFinEquiv
 have gone:E *ᵥv=0:=by
  funext i;change (nativeMatrix 74 77 sender3real04A *ᵥv) i=0
  rw [ev];exact congrFun zero (native04Sender3Row i)
 have rec:((nativeMatrix 74 74 sender3real04L)*E).submatrix id o=Matrix.fromCols (1:Matrix (Fin 74)(Fin 74) K) (-T):=by
  change (nativeMatrix 74 74 sender3real04L * nativeMatrix 74 77 sender3real04A).submatrix id o=_
  rw [native_696_sender3_unprojected_original04_is_the_checked_entire_forward_matrix_product_dec27];exact red
 obtain ⟨s,main,free⟩:=every_verified_original_reduced_row_identity_forces_the_literal_kernel_vector_to_be_the_pivot_chart_of_its_own_free_source_coordinates_dec27 E (nativeMatrix 74 74 sender3real04L) T o rec v gone
 refine ⟨s,?_⟩;funext i
 obtain ⟨c,rfl⟩:=o.surjective i
 cases c with
 | inl i=>exact main i
 | inr k=>
  have fr:(fullSenderKernelThree696 3).submatrix native04Sender3Free id=1:=by
   ext x y;apply ZMod.val_injective 1009
   rw [Matrix.one_apply];change ZMod.val (fullSenderKernelThree696 3 ⟨74+x.val,by omega⟩ y)=_
   rw [each_of_the_four_native_senders_uses_its_own_last_three_Gale_coordinates_as_the_actual_coordinate_vector_on_its_three_kernel_parameters_dec27];split <;>rfl
  calc v (o (.inr k))=s k:=free k
       _=((fullSenderKernelThree696 3).submatrix native04Sender3Free id *ᵥs) k:=by rw [fr,Matrix.one_mulVec]
       _=_:=rfl
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
