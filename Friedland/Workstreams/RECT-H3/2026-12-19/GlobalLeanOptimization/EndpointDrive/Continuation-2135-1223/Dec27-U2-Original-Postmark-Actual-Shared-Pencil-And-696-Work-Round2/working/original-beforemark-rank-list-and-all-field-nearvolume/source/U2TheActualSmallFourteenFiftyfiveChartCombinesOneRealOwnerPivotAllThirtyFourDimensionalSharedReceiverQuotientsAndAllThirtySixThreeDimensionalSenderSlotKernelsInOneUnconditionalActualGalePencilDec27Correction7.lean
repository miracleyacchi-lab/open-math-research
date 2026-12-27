import U2Actual14x55SmallNativeChartOneMarkForAllThirtyTrueFourDimensionalReceiverQuotientsEveryPostmarkThreeDimensionalSenderAndEveryOriginalLabellingDec27Correction7
import U2GenuinePhysicalNativeSenderSlotKernelsAndActualSharedReceiverRowQuotientsConsumeTheSingleCommonFourteenTableAtAllDimensionsToGiveOneActualInjectiveCoefficientArrayDec27TrueSpanClosesByRewritingR3
namespace RectangularH3.Gale
open Module LinearMap Matrix Submodule Set MvPolynomial
open scoped BigOperators
noncomputable section
/-- One *actual local owner pivot*, one set of 30 shared-row marks,
one final shared scalar table on 36 sender slot kernels. The original
row variables are the same on all occurrences of a receiving label,
and one sender index cannot collide with that receiver's own label.
Different senders/receivers do not need their own copy of the mark table.
This is the exact local pencil, not yet its transport to the r actual rank
points or the assertion of GridSpan for this integer format. -/
theorem u2_the_real_local_fourteen_fiftyfive_p_zero_triple_sender_chart_has_one_injective_final_original_coefficient_choice_on_all_thirty_six_native_senders_and_thirty_native_receiver_quotients_dec27 :
 ∃(v:Fin 55→ℂ)(root:(Unit⊕Fin 18)↪Fin 55)(ord:Fin 74≃M2OwnerOut6592135 55 18)
   (ω:M2OwnerVars6592135 55 18→ℂ)(w:Fin 55×Fin 18→Fin 74→ℂ)
   (mark:((Fin 30×Fin 55)×(Fin 7×Fin 18))→ℂ),
 Function.Injective v ∧ (∀i,v i≠0) ∧ IsUnit (((u2SmallActualFM1357.map (eval ω)).submatrix root id).det) ∧
 (∀g,span ℂ (range (fun y=>w (g,y)))=span ℂ (range (fun y i=>eval ω (m2PhysOwnerGen6592135 v g y (ord i))))) ∧
 ∀(send:Fin 36→(Fin 11↪Fin 55))(recv:Fin 30→(Fin 10↪Fin 55)),
 (∀x y i j,send x i≠recv y j)→
 let A:=fun x (g:Fin 11)(l:Fin 7)=>w (send x g,Fin.castLEEmb (by decide:7≤18) l)
 let B:=fun y (q:Fin 10×Fin 7)=>∑h:Fin 18,mark ((y,recv y q.1),(q.2,h)) • w (recv y q.1,h)
 let D:=fun y=>span ℂ (range (B y))
 let Z:=fun x=>u2_actual_sender_space_after_the_initial_uncorrected_row_equation_dec27 (A x)
 (∀y,finrank ℂ ((Fin 74→ℂ)⧸D y)=4) ∧
 ∃g:Fin 30→Fin 36→Fin 11→ℂ,Function.Injective (u2_original_shared_equation_array_on_the_surviving_private_sender_kernels_dec27 Z D g):=by
 classical
 obtain ⟨v,root,ord,ω,w,mark,vinj,vn,pivot,same,all⟩:=u2_on_the_original_fourteen_fiftyfive_chart_all_thirty_receiver_quotients_have_exact_dimension_four_and_all_true_three_dimensional_senders_surject_onto_each_with_the_same_cut_table_dec27
 refine ⟨v,root,ord,ω,w,mark,vinj,vn,pivot,same,?_⟩
 intro send recv disjoint A B D Z
 let lab(x:Fin 36)(y:Fin 30):(Fin 11⊕Fin 10)↪Fin 55:={
  toFun:=Sum.elim (send x) (recv y)
  inj':=by
   intro p q eq
   cases p with
   | inl i=>
    cases q with
    | inl j=>exact congrArg Sum.inl ((send x).injective eq)
    | inr j=>exact False.elim (disjoint x y i j eq)
   | inr i=>
    cases q with
    | inl j=>exact False.elim (disjoint x y j i eq.symm)
    | inr j=>exact congrArg Sum.inr ((recv y).injective eq)}
 have qr(y):finrank ℂ ((Fin 74→ℂ)⧸D y)=4:=(all y (lab 0 y)).2.2.2.1
 refine ⟨qr,?_⟩
 apply u2_the_paper_final_gale_coefficient_array_is_really_injective_on_exactly_all_its_actual_original_slot_kernel_components_of_one_unrounded_p_zero_configuration_dec27 (t:=3)(s:=4) A D
 · exact fun x=>(all 0 (lab x 0)).2.1
 · exact qr
 · decide
 · intro x M allowed vanished ne y
   exact (all y (lab x y)).2.2.2.2 M allowed vanished ne
end
end RectangularH3.Gale
