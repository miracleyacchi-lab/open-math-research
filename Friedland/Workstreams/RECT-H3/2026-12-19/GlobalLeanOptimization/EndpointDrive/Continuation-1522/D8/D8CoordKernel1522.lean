import D8CoordPairCompose1522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
theorem actual_pair_kernel1522 (V : Fin 38 → Fin 13 → ZMod 1009)
    (hv : RectangularH3.Gale.pairZero1422 actualX actualY V) :
    ∃ z, ∀ j i, V j i = fullN.mulVec z (j,i) := by
  have hv' : RectangularH3.Gale.pairZero1422 rawX rawY V := by
    intro r
    have h := hv (labelEquiv r)
    simpa only [actualX,actualY,Equiv.symm_apply_apply] using h
  let v (w : Fin 114) := V (cell w).1 (cell w).2
  let z (f : Fin 57) := v (colEq (.inr f))
  have h := reduced_pair_kernel1522 v (raw_pair_restriction1458 V hv')
  unfold fullN
  refine ⟨z, RectangularH3.Gale.extend_support_frame1458 e reducedN V
    (raw_coordinate_zeros1458 V hv') z ?_⟩
  intro w
  exact (congrArg (fun q : Fin 38 × Fin 13 => V q.1 q.2) (retained_cell1458 w)).trans
    (congrFun h w).symm
#print axioms actual_pair_kernel1522
end RectangularH3.D8Coordinate1522
