import BandPairActualResidual1015
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Supply the literal pair basis to every genuine conormal slice. The
physical normalized receipt alone suffices; no converse or AN is claimed. -/
theorem pilot_actual_pair_slices_of_normalized1248
    (L : Matrix (Fin 135) (Fin 135) (ZMod 1009))
    (hNorm : ∀ (p : Fin 135) (j : Fin 135 ⊕ Fin 34),
      (L * pilotPairMatrix) p (pairPivotFreeSplit1015 j) =
        j.elim (fun q => (1 : Matrix (Fin 135) (Fin 135) (ZMod 1009)) p q)
          (fun q => -pairPilotN (pairPivotFreeSplit1015 (.inl p)) q))
    (u : TensorIndex 13 13 95 → ZMod 1009)
    (hu : ((tangentMatrix pilot1395.coordX pilot1395.coordY pilot1395.coordZ)ᵀ).mulVec u = 0)
    (k : Fin 95) :
    pairPilotN.mulVec (fun j => u ((pairPilotFree j).1,(pairPilotFree j).2,k)) =
      fun p => u (p.1,p.2,k) := by
  have hfree : pairPilotN.submatrix (fun j => pairPivotFreeSplit1015 (.inr j)) id = 1 := by
    simpa only [pairPilotFree_split1015] using pairPilotN_free
  have hz : pilotPairMatrix.mulVec (fun p => u (p.1,p.2,k)) = 0 :=
    actual_pair_equations pilot1395.coordX pilot1395.coordY pilot1395.coordZ u hu k
  simpa only [pairPilotFree_split1015] using
    kernel_reconstruct_of_normalized_table1200 pilotPairMatrix pairPilotN L
      pairPivotFreeSplit1015 hfree hNorm _ hz

#print axioms pilot_actual_pair_slices_of_normalized1248
end RectangularH3.LowDeficit.BAND
