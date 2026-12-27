import U2ForTheTruePostmarkFourteenAtEveryOriginalSenderTheOnlyRemainingTestIsLiteralFullRankOfTheSameOwnerPlanesRestrictedToEachDualHyperplaneContainingTheReceiverDec27RankTypeR2SupMemberR3
import U2TheOriginalCommonMarkedPaper6117MixedGridAtArbitraryTrueRankNeedsOnlyOwnerSumRanksOneUnroundedIntegerBillAndTheActualPostmarkProjectiveFourteenDec27RankTypeR2
namespace RectangularH3.Gale
open Module Submodule
open scoped BigOperators
noncomputable section
theorem u2_a_single_original_marked_rank_list_that_passes_its_literal_three_group_rank_tests_already_spans_the_complete_gale_grid_without_a_projective_sender_supplier_dec27
 {a b c r h:ℕ}{X I Y J:Type}[Fintype X][Fintype I][Fintype Y][Fintype J]
 (hd:h+c=r)(slots:(X×I)⊕(Y×J)≃Fin r)(rows:X⊕Y≃Fin h)
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ):
 let V:=U2ActualOriginalNodalAmbientAtAllMarksDec27 px py
 let U:=u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py
 let B:X→Submodule ℂ V:=fun x=>⨆i:I,U (slots (.inl (x,i)))
 let D:Y→Submodule ℂ V:=fun y=>⨆j:J,U (slots (.inr (y,j)))
 (∀y,(∑j,finrank ℂ (U (slots (.inr (y,j)))))=finrank ℂ (D y))→
 ((∑x,∑i,finrank ℂ (U (slots (.inl (x,i)))))+
    (∑y,∑j,finrank ℂ (U (slots (.inr (y,j)))))≤
    (∑x,finrank ℂ (B x)) + Fintype.card Y * finrank ℂ V)→
 (∀x y (l:V→ₗ[ℂ]ℂ),l≠0→D y≤l.ker→
     (∑i,finrank ℂ (U (slots (.inl (x,i))) ⊓ l.ker : Submodule ℂ V))=
        finrank ℂ (⨆i:I,(U (slots (.inl (x,i))) ⊓ l.ker : Submodule ℂ V) : Submodule ℂ V))→GridSpan a b c r:=by
 classical
 intro V U B D direct bill sections
 apply u2_the_actual_common_mark_unrounded_grouped_rank_bill_consumes_the_real_sections_6117_and_6118_for_any_no_private_grouping_dec27 hd slots rows px py direct bill
 intro x M nz y
 exact ((u2_actual_projective_fourteen_is_exactly_the_sum_rank_test_of_its_real_owner_hyperplane_sections_in_the_receiver_annihilator_dec27
   (fun i:I=>U (slots (.inl (x,i)))) (D y)).mpr (sections x y)) M nz
end
end RectangularH3.Gale
