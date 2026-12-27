import U2EveryAnnihilatorOfThe696RealMarksLivesOnThe148OriginalCellsAndTheRemaining74EquationsAreExactlyTheirPhysicalProductEvaluationsWithNoInverseOrGenericityAssumptionDec27ExactFinCastR2Exact770R3
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open Matrix RectangularH3.Gale
open scoped BigOperators
noncomputable section
def freeGlobalPair696(t:Fin 74):Fin 55×Fin 14:=livePair ⟨74+t.val,by omega⟩
def actualFreeCoordinates696(F:Fin 55→Fin 14→K)(t:Fin 74):K:=
 F (freeGlobalPair696 t).1 (freeGlobalPair696 t).2
/-- The selected free 74 coordinates are physical entries, not a new basis
choice depending on the owner vector. Hence the true raw Gale rows restrict
on the nose without assuming that the four senders or three receivers
already have independent columns. -/
theorem the_original_seven_floor_supported_gale_rows_at_the_696_physical_marking_give_the_identical_seven_rows_on_the_same_74_active_free_cells_dec27
 (F:Fin 74→Fin 55→Fin 14→K)
 (rows:∀z:Fin 7,∀j:Fin 55,∀i:Fin 14,∑k:Fin 74,coefficient z k*F k j i=0):
 ∀z:Fin 7,∀t:Fin 74,∑k:Fin 74,coefficient z k*actualFreeCoordinates696 (F k) t=0:=by
 intro z t
 exact rows z (freeGlobalPair696 t).1 (freeGlobalPair696 t).2
/-- A native upper chart and the projected equations suffice; the actual
raw equations, all-rank list, owner label, and beforechosen coefficients
are unmodified. We expose the strictly forward obligations explicitly. -/
theorem the_actual_original_sparse_696_native_floor_raw_directness_follows_from_each_real_owner_forward_presentation_and_the_joint_seven_identical_equations_without_a_global_det_supplier_dec27
 (N:Fin 74→Matrix (Fin 74) (Fin 7) K)
 (owners:∀k:Fin 74,∀F:Fin 55→Fin 14→K,
   (∀t:Fin 696,∑j:Fin 55,headY t j*(∑i:Fin 14,headX t i*F j i)=0)→
   (∀i:Fin 14,∑j:Fin 55,headY (mark k) j*F j i=0)→
   (∀j:Fin 55,∑i:Fin 14,headX (mark k) i*F j i=0)→
   (∃v:Fin 7→K,actualFreeCoordinates696 F=(N k)*ᵥv) ∧ (actualFreeCoordinates696 F=0→F=0))
 (joint:∀m:Fin 74→Fin 7→K,
    (∀z:Fin 7,∀t:Fin 74,∑k:Fin 74,coefficient z k*((N k)*ᵥm k) t=0)→∀k,m k=0):
 RawFieldDirect2135 mark coefficient headX headY:=by
 classical
 intro F all right left rows
 have h(k:Fin 74): (∃v:Fin 7→K,actualFreeCoordinates696 (F k)=(N k)*ᵥv) ∧ (actualFreeCoordinates696 (F k)=0→F k=0):=
  owners k (F k) (all k) (right k) (left k)
 choose u hu using fun k=>(h k).1
 have partialRows:=the_original_seven_floor_supported_gale_rows_at_the_696_physical_marking_give_the_identical_seven_rows_on_the_same_74_active_free_cells_dec27 F rows
 have fullRows:∀z:Fin 7,∀t:Fin 74,∑k:Fin 74,coefficient z k*((N k)*ᵥu k) t=0:=by
  simpa only [hu] using partialRows
 have zero:=joint u fullRows
 intro k
 apply (h k).2
 rw [hu,zero,Matrix.mulVec_zero]
end
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
