from pathlib import Path as P
import sys
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';j=int(sys.argv[1]);assert j in(0,1,2)
pfx='RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27'
n=f'U2ActualSelectedReceiver{j}AtTheOriginal696MarkingHasAllSeventyIndependentColumnsInItsOwnNativeOwnerBankAndIsKilledByItsSameFourRealQuotientsDec27'
gens=[f'U2TheTrueNative696Receiver{j}OriginalPhysicalPackedProduct{mode}IsTheFullExactMatrixReceiptDec27' for mode in [5,6]]
if not all((q/(g+'.lean')).is_file()for g in gens):raise ValueError('generate requested 05/06 original receipt first')
s=''.join('import '+g+'\n'for g in gens)+f'''
namespace {pfx}
open RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27 Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
theorem original_receiver{j}_at_the_seventfour_genuine_696_slots_has_its_actual_four_annihilating_rows_and_a_true_seventy_column_injective_matrix_with_no_numerical_supplier_dec27:
 receiverFourQuotient696 {j}*originalReceiverBlock696 {j}=0 ∧
 Function.Injective (originalReceiverBlock696 {j}).mulVec:=by
 have R:nativeMatrix 74 70 rc{j}mode5A=originalReceiverBlock696 {j}:=Matrix.ext (receiver{j}_two_pinned_original_right_05_and_06_inputs_are_exactly_the_same_ten_selected_696_owner_planes_and_their_same_first_seventy_rows_dec27)
 obtain ⟨q,first⟩:=receiver{j}_true_native_q_and_leftinverse_receipts_use_the_exact_same_chosen_four_by_74_and_first_70_by_70_physical_matrices_from_the_unchanged_696_marks_dec27
 have zero:nativeMatrix 4 70 rc{j}mode5C=0:=by
  have h:∀(i:Fin 4)(k:Fin 70),ZMod.val (nativeMatrix 4 70 rc{j}mode5C i k)=0:=by decide +kernel
  exact Matrix.ext fun i k=>ZMod.val_injective 1009 (by simpa using h i k)
 have ident:nativeMatrix 70 70 rc{j}mode6C=1:=by
  have h:∀(i k:Fin 70),ZMod.val (nativeMatrix 70 70 rc{j}mode6C i k)=(if i=k then 1 else 0):=by decide +kernel
  ext i k
  apply ZMod.val_injective 1009
  rw [h,Matrix.one_apply]
  split <;> rfl
 refine ⟨?_,?_⟩
 · rw [←q,←R,original696_receiver{j}_true_original_native_stage_5_matrix_product_has_its_literal_scalar_output_dec27,zero]
 · intro x y eq
   have eqn:(nativeMatrix 70 70 rc{j}mode6A)*ᵥx=(nativeMatrix 70 70 rc{j}mode6A)*ᵥy:=by
    rw [first,R]
    funext i
    exact congrFun eq (receiver{j}FirstSeventyNativeRows i)
   have h:=congrArg (fun w:Fin 70→K=>nativeMatrix 70 70 rc{j}mode6L *ᵥw) eqn
   simpa only [Matrix.mulVec_mulVec,original696_receiver{j}_true_original_native_stage_6_matrix_product_has_its_literal_scalar_output_dec27,ident,Matrix.one_mulVec] using h
end {pfx}
'''
f=q/(n+'.lean')
if f.exists():assert f.read_text()==s
else:f.write_text(s)
print(n,len(s))
