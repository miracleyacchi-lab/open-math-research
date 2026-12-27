import U2EachActualPhysicalGroupOfOriginalMarkedOwnerPolarsHasExactlyItsSumOfRanksMinusTheRankOfItsLiteralSumForTheUnroundedFourteenDec27RankTypeR2
import U2TheActualOriginalNoPrivateMixedGridUsesOnlyItsLiteralDirectReceiverGroupsTheTrueSenderBudgetAndEveryFourteenAtOneOriginalListOfRankManyMarksDec27ReusesExactRawArbitraryFieldNodalSpacesR2EntireGroupOnceR3
namespace RectangularH3.Gale
open LinearMap Module Submodule
open scoped BigOperators
noncomputable section
/-- In §6.117/118 all coordinate and owner spaces here are tied to the very
same r marked decomposables. We derive the genuine receiver-directness and
the full summed kernel-to-quotient comparison instead of supplying them.
The projective condition (14) remains a separate unsolved physical test. -/
theorem u2_the_actual_common_mark_unrounded_grouped_rank_bill_consumes_the_real_sections_6117_and_6118_for_any_no_private_grouping_dec27
 {a b c r h:ℕ}{X I Y J:Type}[Fintype X][Fintype I][Fintype Y][Fintype J]
 (hd:h+c=r)(slots:(X×I)⊕(Y×J)≃Fin r)(rows:X⊕Y≃Fin h)
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ):
 let V:=U2ActualOriginalNodalAmbientAtAllMarksDec27 px py
 let U:=u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py
 let Z:X→Submodule ℂ (I→V):=fun x=>
   Submodule.pi Set.univ (fun i=>U (slots (.inl (x,i)))) ⊓
   (∑i:I,(LinearMap.proj i:(I→V)→ₗ[ℂ]V)).ker
 let B:X→Submodule ℂ V:=fun x=>⨆i:I,U (slots (.inl (x,i)))
 let D:Y→Submodule ℂ V:=fun y=>⨆j:J,U (slots (.inr (y,j)))
 (∀y,(∑j,finrank ℂ (U (slots (.inr (y,j)))))=finrank ℂ (D y))→
 ((∑x,∑i,finrank ℂ (U (slots (.inl (x,i)))))+
    (∑y,∑j,finrank ℂ (U (slots (.inr (y,j)))))≤
    (∑x,finrank ℂ (B x)) + Fintype.card Y * finrank ℂ V)→
 (∀x,∀M:Z x,M≠0→∀y,span ℂ (Set.range M.val)⊔D y=⊤)→GridSpan a b c r:=by
 classical
 intro V U Z B D hrec hbill hp
 apply u2_the_genuine_nodal_mixed_original_gale_grid_is_paid_by_only_its_actual_receiver_directness_exact_joint_budget_and_the_original_postmark_nonincidence_dec27 hd slots rows px py
 · intro y
   exact (u2_exact_directness_at_every_marked_owner_of_one_group_iff_its_original_sum_loses_no_dimension_dec27 (fun j:J=>U (slots (.inr (y,j))))).mpr (hrec y)
 · have sender : (∑x,finrank ℂ (Z x)) + (∑x,finrank ℂ (B x)) =
        ∑x,∑i,finrank ℂ (U (slots (.inl (x,i)))) := by
     rw [←Finset.sum_add_distrib]
     exact Finset.sum_congr rfl (fun x _ =>
       u2_the_kernel_of_the_literal_sum_on_the_actual_owner_planes_and_their_physical_sum_have_exactly_the_total_owner_rank_dec27 (fun i:I=>U (slots (.inl (x,i)))))
   have receiver : (∑y,∑j,finrank ℂ (U (slots (.inr (y,j)))))=∑y,finrank ℂ (D y) :=
     Finset.sum_congr rfl (fun y _=>hrec y)
   have quo : (∑y,finrank ℂ (V⧸D y))+(∑y,finrank ℂ (D y))=Fintype.card Y * finrank ℂ V := by
     rw [←Finset.sum_add_distrib]
     simp only [Submodule.finrank_quotient_add_finrank,Finset.sum_const,Finset.card_univ,smul_eq_mul]
   change (∑x,finrank ℂ (Z x))≤∑y,finrank ℂ (V⧸D y)
   omega
 · exact hp
end
end RectangularH3.Gale
