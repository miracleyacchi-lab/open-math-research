import U2EveryNativeOriginalOwnerAtThe696MarksUsesItsOneImmutableSevenColumnPhysicalPlaneAndTheFourNativeSendersTheirOwnLastThreeFreeCoordinatesDec27CompactRowWordsR2
import U2TheActualSevenBy74IntegralGaleTableAtThePrescribed696PointsHasExactlyTheThreeMatchedEdgesAndThreeSinglePhysicalLastSenderEdgesAndNoOthersDec27
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open Matrix
open scoped BigOperators
noncomputable section
def genericOwnedFullRow696 {m:Nat} (lab:Fin m→Fin 74)(g:Fin m→K):
 Matrix (Fin 74) (Fin (m*7)) K:=fun row col=>
 let c:(Fin m×Fin 7):=finProdFinEquiv.symm col
 g c.1*ownerTruePlane696 (lab c.1) row c.2
def flattenOriginalSenderCoordinates696 {m:Nat} (lab:Fin m→Fin 74)(u:Fin 74→Fin 7→K):
 Fin (m*7)→K:=fun col=>let c:(Fin m×Fin 7):=finProdFinEquiv.symm col;u (lab c.1) c.2

theorem each_native_weighted_owner_block_at_696_applied_to_the_unchanged_flattened_seven_coordinates_is_the_true_sum_of_original_owner_vectors_at_the_same_physical_cell_dec27
 {m:Nat}(lab:Fin m→Fin 74)(g:Fin m→K)(u:Fin 74→Fin 7→K)(i:Fin 74):
 (genericOwnedFullRow696 lab g *ᵥ flattenOriginalSenderCoordinates696 lab u) i=
 ∑v:Fin m,g v*((ownerTruePlane696 (lab v))*ᵥu (lab v)) i:=by
 classical
 let ord:Fin m×Fin 7≃Fin (m*7):=finProdFinEquiv
 let term:=fun c:Fin (m*7)=>genericOwnedFullRow696 lab g i c*flattenOriginalSenderCoordinates696 lab u c
 change ∑c:Fin (m*7),term c=_
 rw [←ord.sum_comp term,Fintype.sum_prod_type]
 apply Finset.sum_congr rfl
 intro v _
 rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro h _
 change (g (ord.symm (ord (v,h))).1*ownerTruePlane696 (lab (ord.symm (ord (v,h))).1) i (ord.symm (ord (v,h))).2) *
   u (lab (ord.symm (ord (v,h))).1) (ord.symm (ord (v,h))).2=_
 simp only [Equiv.symm_apply_apply,mul_assoc]

def nativeUnweightedOwnerBlock696 {m:Nat}(lab:Fin m→Fin 74):
 Matrix (Fin 74) (Fin (m*7)) K:=fun i col=>
 let c:(Fin m×Fin 7):=finProdFinEquiv.symm col
 ownerTruePlane696 (lab c.1) i c.2
theorem the_unweighted_native_696_block_of_these_very_owner_labels_is_the_group_sum_with_implicit_coefficients_all_one_dec27
 {m:Nat}(lab:Fin m→Fin 74)(u:Fin 74→Fin 7→K)(i:Fin 74):
 (nativeUnweightedOwnerBlock696 lab *ᵥ flattenOriginalSenderCoordinates696 lab u) i=
 ∑k:Fin m,((ownerTruePlane696 (lab k))*ᵥu (lab k)) i:=by
 have rel:genericOwnedFullRow696 lab (fun _=>1)=nativeUnweightedOwnerBlock696 lab:=by ext;simp [genericOwnedFullRow696,nativeUnweightedOwnerBlock696]
 simpa only [rel,one_mul] using each_native_weighted_owner_block_at_696_applied_to_the_unchanged_flattened_seven_coordinates_is_the_true_sum_of_original_owner_vectors_at_the_same_physical_cell_dec27 lab (fun _=>1) u i

def senderLabel696 (z:Fin 4)(k:Fin 11):Fin 74:=
 if h:z.val<3 then concreteMatchedSlot696 ⟨z.val,h⟩ k else concreteLastSlot696 k
def matchedNumber696(j:Fin 3):Fin 4:=⟨j.val,by omega⟩
def receiverInputs696(j:Fin 3):=flattenOriginalSenderCoordinates696 (concreteReceiverSlot696 j)
def senderInputs696(z:Fin 4):=flattenOriginalSenderCoordinates696 (senderLabel696 z)

/-- From the actual seven rows on ALL 74 original labels. No independent
choice of receiver coordinates or image of the final 63rd label appears. -/
theorem every_true_seven_Gale_row_identically_zero_on_the_same_74_native_owner_planes_gives_the_four_actual_private_sender_equations_and_three_actual_combined_receiver_equations_dec27
 (u:Fin 74→Fin 7→K)
 (all:∀z:Fin 7,∀i:Fin 74,∑t:Fin 74,coefficient z t*((ownerTruePlane696 t)*ᵥu t) i=0):
 (∀z:Fin 4,unweightedOriginalSenderBlock696 z *ᵥ senderInputs696 z u=0) ∧
 (∀j:Fin 3,(originalReceiverBlock696 j *ᵥ receiverInputs696 j u+
   weightedOriginalMatchedBlock696 j *ᵥ senderInputs696 (matchedNumber696 j) u)+ownerTruePlane696 63 *ᵥ u 63=0):=by
 classical
 have hs(i:Fin 74):=the_true_seven_floor_rows_on_the_same_74_owners_are_exactly_the_three_matched_private_sums_and_one_last_private_sum_and_three_native_mixed_relations_dec27 (fun t=>((ownerTruePlane696 t)*ᵥu t) i) (fun z=>all z i)
 have rblock(j:Fin 3):originalReceiverBlock696 j=nativeUnweightedOwnerBlock696 (concreteReceiverSlot696 j):=rfl
 have sblock(z:Fin 4):unweightedOriginalSenderBlock696 z=nativeUnweightedOwnerBlock696 (senderLabel696 z):=rfl
 have wblock(j:Fin 3):weightedOriginalMatchedBlock696 j=genericOwnedFullRow696 (concreteMatchedSlot696 j) (genuineMatchedChoice696 j):=rfl
 have matchLab(j:Fin 3):senderLabel696 (matchedNumber696 j)=concreteMatchedSlot696 j:=by
   funext k; simp [senderLabel696,matchedNumber696,j.isLt]
 refine ⟨?_,?_⟩
 · intro z;funext i
   change (unweightedOriginalSenderBlock696 z *ᵥ flattenOriginalSenderCoordinates696 (senderLabel696 z) u) i=0
   rw [sblock,the_unweighted_native_696_block_of_these_very_owner_labels_is_the_group_sum_with_implicit_coefficients_all_one_dec27]
   by_cases hz:z.val<3
   · simpa only [senderLabel696,dif_pos hz,literal696slot,concreteMatchedSlot696] using (hs i).1 (⟨z.val,hz⟩)
   · simpa only [senderLabel696,dif_neg hz,literal696slot,concreteLastSlot696] using (hs i).2.1
 · intro j;funext i
   change (originalReceiverBlock696 j *ᵥ flattenOriginalSenderCoordinates696 (concreteReceiverSlot696 j) u) i +
    (weightedOriginalMatchedBlock696 j *ᵥ flattenOriginalSenderCoordinates696 (senderLabel696 (matchedNumber696 j)) u) i+
    (ownerTruePlane696 63 *ᵥ u 63) i=0
   rw [rblock,wblock,matchLab,the_unweighted_native_696_block_of_these_very_owner_labels_is_the_group_sum_with_implicit_coefficients_all_one_dec27,each_native_weighted_owner_block_at_696_applied_to_the_unchanged_flattened_seven_coordinates_is_the_true_sum_of_original_owner_vectors_at_the_same_physical_cell_dec27]
   exact (hs i).2.2 j
end
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
