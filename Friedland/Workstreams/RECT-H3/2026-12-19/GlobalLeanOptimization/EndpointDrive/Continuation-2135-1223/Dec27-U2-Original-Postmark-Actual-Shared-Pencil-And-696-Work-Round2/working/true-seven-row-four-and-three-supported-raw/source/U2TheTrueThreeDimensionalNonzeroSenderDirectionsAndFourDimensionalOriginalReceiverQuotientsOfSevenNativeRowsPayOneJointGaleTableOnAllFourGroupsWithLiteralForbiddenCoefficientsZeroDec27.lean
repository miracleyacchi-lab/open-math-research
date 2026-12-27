import U2TheActualSharedMixedSenderCoefficientArrayHasOnePrefixSupportedInjectiveChoiceAcrossAllTrueReceiverRowsWithoutAssumingSurjectivityOntoForbiddenQuotientsDec27
import U2TheSevenOriginalUnroundedGaleRowsWithSeventyFourTrueSlotsGiveTheLiteralHistoricalFloorSupportInTheFourteenFiftyFiveChartFromOnlyTheirPermittedPrivateAndEarlierReceiverCoefficientsDec27
import U2EverySharedCoefficientAtAllDedicatedSenderKernelsAndTheActualReceiverQuotientsIsOneCommonPencilWithNoUnprovedPointwiseSurjectivityAt661Dec27FromTheAcceptedFixedPencilR3
namespace RectangularH3.Gale
open Module LinearMap Submodule
open scoped BigOperators
noncomputable section
/-- This only needs the true (14) for an allowed earlier receiver. In
particular four senders/three receivers are not sampled at all twelve pairs
or assumed to share scalar choices. Each Z is the actual kernel and D the
original cut-quotient. Coordinates are introduced only by equivalences of
the known dimensions, and eliminated in the returned injective map. -/
theorem u2_the_four_actual_three_dimensional_sender_kernels_against_the_three_four_dimensional_receiver_quotients_pay_an_injective_original_true_row_table_with_zeros_in_all_forbidden_floor_positions_dec27
 {V:Type}[AddCommGroup V][Module ℂ V][FiniteDimensional ℂ V]
 (Z:Fin 4→Submodule ℂ (Fin 11→V))(D:Fin 3→Submodule ℂ V)
 (dz:∀i,finrank ℂ (Z i)=3)(dq:∀j,finrank ℂ (V⧸D j)=4)
 (fourteen:∀i,∀z:Z i,z≠0→∀j:Fin 3,j.val<u2trueNumberOfEarlierReceiverRowsDec27 i→
 span ℂ (Set.range z.val)⊔D j=⊤):
 ∃g:Fin 3→Fin 4→Fin 11→ℂ,
 (∀j i,u2trueNumberOfEarlierReceiverRowsDec27 i≤j.val→∀l,g j i l=0) ∧
 Function.Injective (u2_original_shared_equation_array_on_the_surviving_private_sender_kernels_dec27 Z D g):=by
 classical
 let E(i:Fin 4):(Fin 3→ℂ)≃ₗ[ℂ]Z i:=LinearEquiv.ofFinrankEq ℂ _ _ (by simp [dz])
 let F(j:Fin 3):(V⧸D j)≃ₗ[ℂ](Fin 4→ℂ):=LinearEquiv.ofFinrankEq ℂ _ _ (by simp [dq])
 let localSum(i:Fin 4)(g:Fin 11→ℂ):Z i→ₗ[ℂ]V:=∑l:Fin 11,g l • (LinearMap.proj l).comp (Z i).subtype
 let A(i:Fin 4)(j:Fin 3):(Fin 11→ℂ)→ₗ[ℂ]((Fin 3→ℂ)→ₗ[ℂ](Fin 4→ℂ)):={
  toFun:=fun g=>(F j).toLinearMap.comp ((D j).mkQ.comp ((localSum i g).comp (E i).toLinearMap))
  map_add':=by intro g h;ext z k;simp [localSum,add_smul,Finset.sum_add_distrib]
  map_smul':=by intro c g;ext z k;simp [localSum,Finset.smul_sum,smul_smul] }
 have eq(i j g z):A i j g z=F j ((D j).mkQ (∑l:Fin 11,g l • (E i z).val l)):=by
  simp [A,localSum,LinearMap.sum_apply]
 have reach(i:Fin 4)(j:Fin 3)(can:j.val<u2trueNumberOfEarlierReceiverRowsDec27 i)(z:Fin 3→ℂ)(nz:z≠0):
  Function.Surjective (fun g:Fin 11→ℂ=>A i j g z):=by
  intro u
  have active:E i z≠0:=fun h=>nz ((E i).injective (h.trans (map_zero _).symm))
  obtain ⟨v,vq⟩:=(D j).mkQ_surjective ((F j).symm u)
  have each:v∈span ℂ (Set.range (E i z).val)⊔D j:=by rw [fourteen i _ active j can];exact mem_top
  obtain ⟨w,ws,d,dd,plus⟩:=Submodule.mem_sup.mp each
  obtain ⟨g,coeff⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp ws
  refine ⟨g,?_⟩
  rw [eq,←coeff]
  have no:(D j).mkQ d=0:=(Submodule.Quotient.mk_eq_zero _).mpr dd
  have same:(D j).mkQ w=(F j).symm u:=by simpa only [←plus,map_add,no,add_zero] using vq
  rw [same,(F j).apply_symm_apply]
 obtain ⟨_,_,_,_,_,bud,lim,mono⟩:=u2_the_genuine_four_senders_three_receivers_each_of_their_original_seventyfour_owners_and_their_prefix_budgets_are_exactly_the_original_native_floor_interval_order_dec27
 obtain ⟨h,none,inj⟩:=u2_every_one_of_the_actual_original_allowed_receiver_rows_supplies_its_own_true_fourteen_then_the_single_combined_triangular_sender_array_has_full_column_rank_without_using_any_forbidden_coefficient_dec27 3 4 A u2trueNumberOfEarlierReceiverRowsDec27 lim mono reach (by simpa only [Module.finrank_pi,Fintype.card_fin] using bud)
 let g:Fin 3→Fin 4→Fin 11→ℂ:=fun j i=>h i j
 refine ⟨g,fun j i stop l=>congrFun (none i j stop) l,?_⟩
 intro z w same
 let uz(i:Fin 4):Fin 3→ℂ:=(E i).symm (z i)
 let uw(i:Fin 4):Fin 3→ℂ:=(E i).symm (w i)
 have both:uz=uw:=by
  apply inj
  funext j
  have pr:=congrArg (F j) (congrFun same j)
  change F j ((D j).mkQ (∑i:Fin 4,∑l:Fin 11,g j i l • (z i).val l))=
    F j ((D j).mkQ (∑i:Fin 4,∑l:Fin 11,g j i l • (w i).val l)) at pr
  simp only [eq,uz,uw,LinearEquiv.apply_symm_apply]
  simpa only [g,map_sum] using pr
 funext i
 exact (E i).symm.injective (congrFun both i)
end
end RectangularH3.Gale
