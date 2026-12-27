import U2OneOriginalListOfTheRankManyPairsDefinesItsTrueCommonNodalKernelAndEachExactPolarBeforeSenderLabellingWithoutAnyLinearPresentationSupplierDec27ReusesExactRawArbitraryFieldNodalSpacesR2
import U2TheTrueSharedRowPencilOnOneBeforeMarkedOriginalRankListReturnsTheActualCompleteGaleRelationAndGridWithoutAnyIndependentFullGammaRowRankSupplierDec27EntireGroupOnceR2
namespace RectangularH3.Gale
open Nodal LinearMap Module Submodule
open scoped BigOperators
noncomputable section
/-- Fully literal separate-probe-free p=0 endpoint. No abstract V,
enc, U, Z, D, incidence-pencil injectivity, recovery, or Grid supplier
appears in the assumptions. Its three remaining inputs are precisely
the receiver directness, total genuine dimensions, and (14) at the
same original r marks for EVERY nonzero native postmark sender. -/
theorem u2_the_genuine_nodal_mixed_original_gale_grid_is_paid_by_only_its_actual_receiver_directness_exact_joint_budget_and_the_original_postmark_nonincidence_dec27
 {a b c r h:ℕ}{X I Y J:Type}[Fintype X][Fintype I][Fintype Y][Fintype J]
 (hd:h+c=r)(slots:(X×I)⊕(Y×J)≃Fin r)(rows:X⊕Y≃Fin h)
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ):
 let V:=U2ActualOriginalNodalAmbientAtAllMarksDec27 px py
 let U:=u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py
 let Z:X→Submodule ℂ (I→V):=fun x=>
   Submodule.pi Set.univ (fun i=>U (slots (.inl (x,i)))) ⊓
   (∑i:I,(LinearMap.proj i:(I→V)→ₗ[ℂ]V)).ker
 let D:Y→Submodule ℂ V:=fun y=>⨆j:J,U (slots (.inr (y,j)))
 (∀y,∀f:J→V,(∀j,f j∈U (slots (.inr (y,j))))→(∑j,f j)=0→∀j,f j=0)→
 ((∑x,finrank ℂ (Z x))≤∑y,finrank ℂ (V⧸D y))→
 (∀x,∀M:Z x,M≠0→∀y,span ℂ (Set.range M.val)⊔D y=⊤)→GridSpan a b c r:=by
 classical
 intro V U Z D direct budget actual
 apply u2_shared_coefficients_on_one_true_beforemarked_native_rank_list_really_build_the_original_complete_grid_from_the_literal_postmark_fourteen_and_dimension_budget_dec27 hd slots rows px py V.subtype Subtype.val_injective U _ Z D _ _ direct budget actual
 · intro p F ann
   exact ((u2_original_nodal_ann_has_a_unique_literal_representation_in_the_actual_common_tensor_coefficient_kernel_and_exact_fixed_owner_polar_dec27 px py p F).mp ann).exists
 · intro x m mem zero
   refine ⟨Submodule.mem_pi.mpr (fun i _=>mem i),LinearMap.mem_ker.mpr ?_⟩
   simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using zero
 · intro y j;exact le_iSup (fun j:J=>U (slots (.inr (y,j)))) j
end
end RectangularH3.Gale
