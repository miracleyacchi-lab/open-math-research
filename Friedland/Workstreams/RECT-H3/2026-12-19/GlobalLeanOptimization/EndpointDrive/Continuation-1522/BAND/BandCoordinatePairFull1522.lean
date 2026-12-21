import BandCoordinatePairCompose1522
namespace RectangularH3.BandCoordinate1458
open Matrix
theorem actual_pair_kernel1522 (V : Fin 13 → Fin 13 → ZMod 1009)
    (hv : RectangularH3.Gale.pairZero1422 rawX rawY V) :
    ∃ z, ∀ j i, V j i = fullN.mulVec z (j,i) := by
  let v (w : Fin 51) := V (cell w).1 (cell w).2
  let z (f : Fin 34) := v (columnEquiv (.inr f))
  have hp := reduced_pair_kernel1522 v (raw_pair_restriction1458 V hv)
  refine ⟨z, RectangularH3.Gale.extend_support_frame1458 e reducedN V
    (raw_coordinate_zeros1458 V hv) z ?_⟩
  intro w
  exact (congrArg (fun q : Fin 13 × Fin 13 => V q.1 q.2) (retained_cell1458 w)).trans
    (congrFun hp w).symm
#print axioms actual_pair_kernel1522
end RectangularH3.BandCoordinate1458
