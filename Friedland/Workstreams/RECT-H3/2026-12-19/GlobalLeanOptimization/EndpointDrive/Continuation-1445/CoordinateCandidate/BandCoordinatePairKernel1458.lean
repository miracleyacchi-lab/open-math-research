import BandCoordinatePairFree1458
import BandCoordinatePairFormula1458
import BandCoordinateNormPacked1458
import BandNormalizedKernelBridge1200
namespace RectangularH3.BandCoordinate1458
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] columnEquiv e physical rhs u rawX rawY cell nn
theorem reduced_pair_kernel1458 (v : Fin 51 → ZMod 1009)
    (hv : Matrix.mulVec (physical : Matrix (Fin 17) (Fin 51) (ZMod 1009)) v = 0) :
    reducedN.mulVec (fun f => v (columnEquiv (.inr f))) = v := by
  apply RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
    physical reducedN (fun i j => u i j) columnEquiv _ _ v hv
  · ext f g
    change (nn (columnEquiv (.inr f)) g : ZMod 1009) = _
    rw [fin_id, Matrix.one_apply]
    split <;> rfl
  · intro i j
    change (∑ k : Fin 17, (u i k : ZMod 1009) * physical k (columnEquiv j)) = _
    rw [normalization_packed1458]
    cases j with
    | inl t =>
        rw [normPivot, Sum.elim_inl, Matrix.one_apply]
        split <;> rfl
    | inr t =>
        rw [normFree, Sum.elim_inr, ZMod.natCast_mod,
          Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt _ (by decide)))]
        change (1009 : ZMod 1009) - (nn (columnEquiv (.inl i)) t : ZMod 1009) =
          -(nn (columnEquiv (.inl i)) t : ZMod 1009)
        rw [show (1009 : ZMod 1009) = 0 by decide,zero_sub]
theorem actual_pair_kernel1458 (V : Fin 13 → Fin 13 → ZMod 1009)
    (hv : RectangularH3.Gale.pairZero1422 rawX rawY V) :
    ∃ z, ∀ j i, V j i = fullN.mulVec z (j,i) := by
  let v (w : Fin 51) := V (cell w).1 (cell w).2
  let z (f : Fin 34) := v (columnEquiv (.inr f))
  have hp := reduced_pair_kernel1458 v (raw_pair_restriction1458 V hv)
  refine ⟨z, RectangularH3.Gale.extend_support_frame1458 e reducedN V
    (raw_coordinate_zeros1458 V hv) z ?_⟩
  intro w
  rw [retained_cell1458]
  exact (congrFun hp w).symm
#print axioms reduced_pair_kernel1458
#print axioms actual_pair_kernel1458
end RectangularH3.BandCoordinate1458
