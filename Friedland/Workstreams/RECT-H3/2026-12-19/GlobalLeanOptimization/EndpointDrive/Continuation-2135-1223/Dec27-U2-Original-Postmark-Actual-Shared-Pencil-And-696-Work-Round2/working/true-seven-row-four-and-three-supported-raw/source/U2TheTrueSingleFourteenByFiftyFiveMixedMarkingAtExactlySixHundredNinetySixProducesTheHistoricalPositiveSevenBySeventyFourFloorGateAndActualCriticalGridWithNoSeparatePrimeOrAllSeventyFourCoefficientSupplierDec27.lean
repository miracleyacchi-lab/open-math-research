import U2TheTrueThreeDimensionalNonzeroSenderDirectionsAndFourDimensionalOriginalReceiverQuotientsOfSevenNativeRowsPayOneJointGaleTableOnAllFourGroupsWithLiteralForbiddenCoefficientsZeroDec27
import U2TheActualSparseBeforemarkedSenderReceiverArrayDirectlyPaysTheLiteralOriginalRawFieldDirectPredicateAtItsSelectedEntriesInsideTheTrueUnshortenedRankListWithoutChangingTheFinalFloorLabelsDec27
import U2TheActualOriginalEffectiveFloorRawPeriodHitAtAnyShapeFollowsFromOneComplexFloorSupportedGaleWitnessWithNoSeparatelyPaidFiniteFieldMatrixOrIntegerMarkSupplierDec27
import U2OneOriginalListOfTheRankManyPairsDefinesItsTrueCommonNodalKernelAndEachExactPolarBeforeSenderLabellingWithoutAnyLinearPresentationSupplierDec27ReusesExactRawArbitraryFieldNodalSpacesR2
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale RectangularH3.Nodal Module LinearMap Submodule
open scoped BigOperators
noncomputable section
/-- Important single canonical shape: a true 14×55×630 chart with its
four true Z of dimension three, three independent ten-owner receivers of
codimension four, and only nine allowed (14) checks has already been paid
by historical #133. This is conditional on THAT single actual 696-mark
chart, which is not supplied here, and never asserts a new residual point.
The integer coefficients and the prime are produced, not assumed. -/
theorem u2_the_true_four_sender_three_receiver_local_chart_at_fourteen_fiftyfive_pays_the_entire_positive_original_historical_floor_gate_and_true_rank_grid_after_only_nine_permitted_projective_pairs_dec27
 (e:Fin 74↪Fin 696)(px:Fin 696→Fin 14→ℂ)(py:Fin 696→Fin 55→ℂ):
 let V:=U2ActualOriginalNodalAmbientAtAllMarksDec27 px py
 let U:=fun q:Fin 74=>u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py (e q)
 let slots:=u2trueSeventyFourSlotsOrderDec27
 let Z:Fin 4→Submodule ℂ (Fin 11→V):=fun x=>
   Submodule.pi Set.univ (fun i=>U (slots (.inl (x,i)))) ⊓
   (∑i:Fin 11,(LinearMap.proj i:(Fin 11→V)→ₗ[ℂ]V)).ker
 let D:Fin 3→Submodule ℂ V:=fun y=>⨆j:Fin 10,U (slots (.inr (y,j)))
 (∀i,finrank ℂ (Z i)=3)→(∀j,finrank ℂ (V⧸D j)=4)→
 (∀y,∀m:Fin 10→V,(∀j,m j∈U (slots (.inr (y,j))))→(∑j,m j)=0→∀j,m j=0)→
 (∀i,∀z:Z i,z≠0→∀j:Fin 3,j.val<u2trueNumberOfEarlierReceiverRowsDec27 i→
 span ℂ (Set.range z.val)⊔D j=⊤)→
 effectiveFloorRawPeriodHit560185 14 55 630 ∧ GridSpan 14 55 630 696:=by
 classical
 intro V U slots Z D zdim ddim direct fourteen
 obtain ⟨g,zero,inj⟩:=u2_the_four_actual_three_dimensional_sender_kernels_against_the_three_four_dimensional_receiver_quotients_pay_an_injective_original_true_row_table_with_zeros_in_all_forbidden_floor_positions_dec27 Z D zdim ddim fourteen
 let G:Fin 7→Fin 74→ℂ:=fun z q=>u2TrueSharedRowsFourThreeDec27 g (u2trueSevenRowsOrderDec27.symm z) (slots.symm q)
 have support:M2FloorSupport2135 7 0 74 G:=u2_the_single_native_mixed_table_with_four_senders_and_three_receivers_is_historically_floor_supported_at_m_zero_seven_rows_and_seventyfour_true_marks_without_requiring_disallowed_gale_corrections_dec27 g zero
 have raw:RawFieldDirect2135 e G px py:=by
  have eq: u2TrueSharedRowsFourThreeDec27 g=u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27 (J:=Fin 10) g:=by
    funext i q;cases i <;> rcases q with ⟨x,j⟩|⟨y,h⟩ <;> rfl
  dsimp only [G]
  rw [eq]
  apply u2_the_single_marked_mixed_matrix_which_pays_the_actual_shared_quotients_is_genuinely_raw_direct_on_its_distinct_selected_owners_inside_the_full_original_r_mark_list_dec27 e slots u2trueSevenRowsOrderDec27 px py V.subtype Subtype.val_injective U _ Z D _ _ direct g inj
  · intro p F ann
    exact ((u2_original_nodal_ann_has_a_unique_literal_representation_in_the_actual_common_tensor_coefficient_kernel_and_exact_fixed_owner_polar_dec27 px py (e p) F).mp ann).exists
  · intro x m used vanish
    refine ⟨Submodule.mem_pi.mpr (fun i _=>used i),LinearMap.mem_ker.mpr ?_⟩
    simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using vanish
  · intro y j
    exact le_iSup (fun j:Fin 10=>U (slots (.inr (y,j)))) j
 have rank:expected 14 55 630=696:=by decide
 apply u2_the_authentic_historical_onehundredthirtythree_gate_and_its_real_critical_grid_follow_from_one_same_complex_floor_supported_raw_gale_tuple_without_separately_supplying_any_prime_or_integral_polars_dec27 (k:=7)(m:=0)(p:=74) (by constructor <;> decide) (by decide) (by decide) (by decide) e G px py support raw
end
end RectangularH3.Backwards107.YearEnd
