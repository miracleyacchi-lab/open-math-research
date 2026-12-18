import ElevenScalarMarkedSystem

namespace RectangularH3.ElevenCore

theorem scalarProduct_add_both (x u : Fin 9 → ℂ) (y v : Fin 6 → ℂ) :
    scalarProduct (x+u) (y+v) =
      scalarProduct x y + scalarProduct u y +
      scalarProduct x v + scalarProduct u v := by
  funext p
  simp only [scalarProduct, Pi.add_apply]
  ring

theorem scalarIncidence_expansion (z : Fin 13 → ℂ)
    (hz : Function.Injective z) (d : ScalarVariations)
    (P : fixedMarkSystems z) (j : Fin 35) :
    scalarIncidence z (scalarBaseFactors z + d) P j =
      scalarEvaluation z
        (scalarProduct (d j).1 (scalarBaseFactors z j).2 +
         scalarProduct (scalarBaseFactors z j).1 (d j).2) +
      P.val (scalarProduct (scalarBaseFactors z j).1 (scalarBaseFactors z j).2) +
      scalarEvaluation z (scalarProduct (d j).1 (d j).2) +
      P.val (scalarProduct (d j).1 (scalarBaseFactors z j).2 +
         scalarProduct (scalarBaseFactors z j).1 (d j).2 +
         scalarProduct (d j).1 (d j).2) := by
  have h0 := congrFun (scalarIncidence_base z hz) j
  change scalarEvaluation z
    (scalarProduct (scalarBaseFactors z j).1 (scalarBaseFactors z j).2) = 0 at h0
  change (scalarEvaluation z + P.val)
    (scalarProduct ((scalarBaseFactors z j).1 + (d j).1)
      ((scalarBaseFactors z j).2 + (d j).2)) = _
  rw [scalarProduct_add_both]
  simp only [LinearMap.add_apply, map_add, h0, zero_add]
  abel

end RectangularH3.ElevenCore
