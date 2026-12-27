import U2TheSevenActualMixedFloorRowsAtThe696MarksTranslateLiterallyIntoFourNativeSenderKernelAndThreeReceiverBlockEquationsOnAllTheSameOwnerCoordinatesDec27CW2ExactSenderInputsR2SumLabelR3
import U2TheMatchedBeforeQuotientMatricesOnTheGenuine696TableReallyAreTheOriginalWeightedOwnerSumsOfTheSameFourNativeSenderKernelsAndTheSlot63ProjectionUsesTheActualSeventhCoordinatesDec27CW2
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open Matrix
open scoped BigOperators
noncomputable section
private theorem true_all_matched_before_696 (j:Fin 3):
 weightedOriginalMatchedBlock696 j*fullSenderKernelThree696 (matchedNumber696 j)=matchedBefore696 j:=by
 fin_cases j
 · exact genuine_matched_owner_group_0_as_defined_using_the_unchanged_beforemarked_696_coefficient_table_applied_to_its_physical_sender_three_equals_its_exact_unprojected_image_dec27
 · exact genuine_matched_owner_group_1_as_defined_using_the_unchanged_beforemarked_696_coefficient_table_applied_to_its_physical_sender_three_equals_its_exact_unprojected_image_dec27
 · exact genuine_matched_owner_group_2_as_defined_using_the_unchanged_beforemarked_696_coefficient_table_applied_to_its_physical_sender_three_equals_its_exact_unprojected_image_dec27
private theorem zero_at_every_physical_label_in_flattened_696_group {m:Nat}
 (lab:Fin m→Fin 74)(u:Fin 74→Fin 7→K)(h:flattenOriginalSenderCoordinates696 lab u=0)(i:Fin m):u (lab i)=0:=by
 funext k
 have hk:=congrFun h (finProdFinEquiv (i,k))
 simpa only [flattenOriginalSenderCoordinates696,Equiv.symm_apply_apply,Pi.zero_apply] using hk

/-- The only surviving assumptions concern the exact 04–06 matrix receipts,
not the six joint edges, a free rank certificate, additional marks or a
substitute receiver map. Every selected 7-vector and auxiliary 3-vector
in this proof ranges over the original native witness field. -/
theorem at_the_true696_marking_the_joint_seven_actual_gale_rows_on_the_518_original_native_coordinates_are_injective_from_only_the_four_unprojected_sender_kernels_and_three_true_receiver_receipts_dec27
 (sender:∀j:Fin 4,∀v:Fin 77→K,unweightedOriginalSenderBlock696 j *ᵥv=0→∃x:Fin 3→K,v=fullSenderKernelThree696 j *ᵥx)
 (recs:∀j:Fin 3,receiverFourQuotient696 j*originalReceiverBlock696 j=0 ∧ Function.Injective (originalReceiverBlock696 j).mulVec)
 (u:Fin 74→Fin 7→K)
 (rows:∀z:Fin 7,∀i:Fin 74,∑k:Fin 74,coefficient z k*((ownerTruePlane696 k)*ᵥu k) i=0):
 ∀k,u k=0:=by
 classical
 obtain ⟨privateRows,receiverRows⟩:=every_true_seven_Gale_row_identically_zero_on_the_same_74_native_owner_planes_gives_the_four_actual_private_sender_equations_and_three_actual_combined_receiver_equations_dec27 u rows
 choose par form using fun j=>sender j (senderInputs696 j u) (privateRows j)
 have slot63:u 63=sevenCoordinatesOfTheSameLastSender *ᵥpar 3:=by
  funext k
  let x:Fin 77:=finProdFinEquiv ((0:Fin 11),k)
  have inp:senderInputs696 3 u x=u 63 k:=by
   simp only [x,senderInputs696,flattenOriginalSenderCoordinates696,Equiv.symm_apply_apply];rfl
  have same:x=(⟨k.val,by omega⟩:Fin 77):=by apply Fin.ext;simp [x,finProdFinEquiv]
  calc u 63 k=senderInputs696 3 u x:=inp.symm
       _=(fullSenderKernelThree696 3 *ᵥpar 3) x:=congrFun (form 3) x
       _=(sevenCoordinatesOfTheSameLastSender *ᵥpar 3) k:=by
           rw [same,actual_last_original_slot63_and_its_seven_before_coordinates_are_identical_to_the_two_small_input_matrices_of_the_checked_common_last_sender_product_dec27.2];rfl
 have R(j:Fin 3):((originalReceiverBlock696 j *ᵥ receiverInputs696 j u)+matchedBefore696 j *ᵥ par (matchedNumber696 j))+theSingleLastBefore696 *ᵥ par 3=0:=by
  have v:=receiverRows j
  rw [form,slot63,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,true_all_matched_before_696,
   ←actual_last_original_slot63_and_its_seven_before_coordinates_are_identical_to_the_two_small_input_matrices_of_the_checked_common_last_sender_product_dec27.1,
   ←the_very_same_last_native_unprojected_696_sender_image_is_the_true_slot_63_sevenplane_times_its_actual_three_kernel_vectors_dec27] at v
  exact v
 obtain ⟨last,matches⟩:=the_actual_four_before_quotient_sender_vectors_are_forced_zero_by_the_three_genuine_696_receiver_rows_even_with_the_full_native_receiver_private_contributions_dec27
  (fun j=>originalReceiverBlock696 j *ᵥ receiverInputs696 j u) (fun j=>par (matchedNumber696 j)) (par 3)
  (fun j=>by rw [Matrix.mulVec_mulVec,(recs j).1,Matrix.zero_mulVec]) R
 have allPar(j:Fin 4):par j=0:=by
  by_cases h:j.val<3
  · let y:Fin 3:=⟨j.val,h⟩
    exact (show matchedNumber696 y=j from Fin.ext rfl) ▸ matches y
  · have e:j=3:=by apply Fin.ext;change j.val=3;omega
    simpa only [e] using last
 have noneS(j:Fin 4):senderInputs696 j u=0:=by rw [form,allPar,Matrix.mulVec_zero]
 have noneR(j:Fin 3):receiverInputs696 j u=0:=by
  apply (recs j).2
  simpa only [allPar,Matrix.mulVec_zero,add_zero] using R j
 intro k
 obtain ⟨s,h⟩:=literal696order.surjective k
 change literal696slot s=k at h
 subst k
 rcases s with ⟨j,k⟩ | (⟨j,k⟩ | k)
 · exact zero_at_every_physical_label_in_flattened_696_group (concreteReceiverSlot696 j) u (noneR j) k
 · have h:=zero_at_every_physical_label_in_flattened_696_group (senderLabel696 (matchedNumber696 j)) u (noneS (matchedNumber696 j)) k
   simpa [senderLabel696,matchedNumber696,j.isLt,concreteMatchedSlot696,literal696slot] using h
 · exact zero_at_every_physical_label_in_flattened_696_group (senderLabel696 3) u (noneS 3) k
end
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
