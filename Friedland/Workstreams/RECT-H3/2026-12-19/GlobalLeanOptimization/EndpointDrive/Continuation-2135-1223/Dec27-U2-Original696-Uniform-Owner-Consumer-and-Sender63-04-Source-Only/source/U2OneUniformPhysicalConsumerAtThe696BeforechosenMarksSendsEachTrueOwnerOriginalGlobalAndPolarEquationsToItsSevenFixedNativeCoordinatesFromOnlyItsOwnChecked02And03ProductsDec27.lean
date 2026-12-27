import U2TheOriginalGlobalAnnihilatorAtAll696RealMarksIsAlwaysAndLiterallyReconstructedFromItsOwn74DistinguishedPhysicalCoordinateValuesWithoutAGenericityOrRankHypothesisDec27ExactSparseR4
import U2TheSeventyFourGenuineOwnerPolarMapsAtTheAdoptedSparse696MarksAreExactlyTheLeftAndRightOriginalCoordinateContractionsOnTheSame148LiveCellsDec27LiteralSplit770R4
import U2TheSevenOriginalGaleEquationsAtAll696BeforechosenMarksRestrictDirectlyToTheirOwn74FreePhysicalCellsWithoutChangingTheMarkedCoefficientsOrTheOwnerCoordinatesDec27LiteralSplit770R4
import U2EveryOneOfThe74RealOwnerPolarChartsAtThe696MarksUsesTheSameSevenNativeBilinearCellsAndTheSame67RowsExceptTwoLiteralExchangesAtOwner33Dec27
import U2EveryNativeOriginalOwnerAtThe696MarksUsesItsOneImmutableSevenColumnPhysicalPlaneAndTheFourNativeSendersTheirOwnLastThreeFreeCoordinatesDec27
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27 Matrix
open scoped BigOperators
noncomputable section
def genuineAllPolar696 (o:Fin 74):Matrix (Fin 69) (Fin 148) K:=fun i q=>
 ((finSumFinEquiv:(Fin 55⊕Fin 14)≃Fin 69).symm i).elim
 (fun j=>actualSparsePolarLeft696 o j q) (fun j=>actualSparsePolarRight696 o j q)
def true67Effective696(o:Fin 74):Matrix (Fin 67) (Fin 74) K:=
 (genuineAllPolar696 o*nativeMatrix 148 74 actualFreePlane74).submatrix (selectedPolarRow o) id

/-- One and the same physical consumer for all 74 owners. 02 is the original
69-by-148 polar evaluation on the *physical* 148-by-74 global basis; 03
is a row combination on the true selected 67 rows. No free minor,
secondary copy of the native matrix, or rank premise is supplied. -/
theorem for_every_fixed_696_owner_its_original_global_and_two_polar_equations_give_the_exact_forward_chart_on_its_own_seven_original_entries_as_soon_as_its_two_literal_row_product_receipts_are_checked_dec27
 (o:Fin 74)(W:Matrix (Fin 67) (Fin 67) K)
 (red:(W*true67Effective696 o).submatrix id commonOwnerColumnOrder696=
  Matrix.fromCols (1:Matrix (Fin 67) (Fin 67) K) (-((ownerTruePlane696 o).submatrix commonPolarPivot id)))
 (F:Fin 55→Fin 14→K)
 (all:∀t:Fin 696,∑j:Fin 55,headY t j*(∑i:Fin 14,headX t i*F j i)=0)
 (right:∀i:Fin 14,∑j:Fin 55,headY (mark o) j*F j i=0)
 (left:∀j:Fin 55,∑i:Fin 14,headX (mark o) i*F j i=0):
 (∃v:Fin 7→K,actualFreeCoordinates696 F=(ownerTruePlane696 o)*ᵥv) ∧
 (actualFreeCoordinates696 F=0→F=0):=by
 classical
 let live:Fin 148→K:=fun q=>F (livePair q).1 (livePair q).2
 let u:=actualFreeCoordinates696 F
 obtain ⟨dead,g⟩:=the_actual_696_beforemarked_global_annihilator_vanishes_on_all_622_tail_coordinates_and_its_remaining_148_are_exactly_the_fixed_plane_of_its_own_74_free_cells_dec27 F all
 have globalEq:live=nativeMatrix 148 74 actualFreePlane74 *ᵥu:=g
 obtain ⟨pl,pr⟩:=each_true_polar_equation_on_the_first_seventyfour_original_marks_uses_the_literal_left_and_right_coordinate_contractions_of_the_same_148_native_live_entries_dec27 o F dead
 have pzero:genuineAllPolar696 o *ᵥlive=0:=by
  funext i
  let e:(Fin 55⊕Fin 14)≃Fin 69:=finSumFinEquiv
  obtain ⟨t,rfl⟩:=e.surjective i
  cases t with
  | inl j=>
    simpa only [genuineAllPolar696,e,Equiv.symm_apply_apply,Sum.elim_inl,Matrix.mulVec,dotProduct,live,Pi.zero_apply] using (pl j).trans (left j)
  | inr j=>
    simpa only [genuineAllPolar696,e,Equiv.symm_apply_apply,Sum.elim_inr,Matrix.mulVec,dotProduct,live,Pi.zero_apply] using (pr j).trans (right j)
 have vzero:(genuineAllPolar696 o*nativeMatrix 148 74 actualFreePlane74)*ᵥu=0:=by
  rw [←Matrix.mulVec_mulVec,←globalEq,pzero]
 have ez:true67Effective696 o *ᵥu=0:=by
  funext i;exact congrFun vzero (selectedPolarRow o i)
 obtain ⟨v,piv,fre⟩:=every_verified_original_reduced_row_identity_forces_the_literal_kernel_vector_to_be_the_pivot_chart_of_its_own_free_source_coordinates_dec27 (true67Effective696 o) W ((ownerTruePlane696 o).submatrix commonPolarPivot id) commonOwnerColumnOrder696 red u ez
 have ident:(ownerTruePlane696 o).submatrix commonSevenCellIndex id=1:=by
  ext i j
  apply ZMod.val_injective 1009
  change ZMod.val (ownerTruePlane696 o (sharedFreeSeven696 i) j)=_
  rw [each_selected_native_owner_basis_from_the_same_original_696_point_set_has_its_seven_own_coordinate_slots_as_an_exact_identity_dec27,Matrix.one_apply]
  by_cases h:i=j <;> simp [h]
 constructor
 · refine ⟨v,?_⟩
   funext i;obtain ⟨t,rfl⟩:=commonOwnerColumnOrder696.surjective i
   cases t with
   | inl t=>exact piv t
   | inr t=>
     calc u (commonOwnerColumnOrder696 (.inr t))=v t:=fre t
          _=(((ownerTruePlane696 o).submatrix commonSevenCellIndex id)*ᵥv) t:=by rw [ident,Matrix.one_mulVec]
          _=_:=rfl
 · intro hz
   have uz:u=0:=hz
   have lv:live=0:=by rw [globalEq,uz,Matrix.mulVec_zero]
   let e:(Fin 148⊕Fin 622)≃(Fin 55×Fin 14):=(finSumFinEquiv.trans actualCellOrder696).trans finProdFinEquiv.symm
   funext j i
   obtain ⟨t,ht⟩:=e.surjective (j,i)
   cases t with
   | inl t=>
     have v':F (e (.inl t)).1 (e (.inl t)).2=0:=congrFun lv t
     simpa only [ht] using v'
   | inr t=>
     have v':F (e (.inr t)).1 (e (.inr t)).2=0:=dead t
     simpa only [ht] using v'
end
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
