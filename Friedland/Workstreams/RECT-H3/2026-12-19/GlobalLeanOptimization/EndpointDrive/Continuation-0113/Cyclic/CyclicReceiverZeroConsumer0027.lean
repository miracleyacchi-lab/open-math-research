import CyclicCompletedRow0005
import CyclicExactRoster2342
import G29OneTargetZeroProjected

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial

/-- Fixed receiver 0's actual local seed, in the literal polynomial row
family used for the eventual 25-receiver simultaneous selection. -/
theorem receiver_zero_completed_row0027 :
    ∃ t : RawYZ2320 → ℂ, Function.Surjective
      ((cyclicCompletedRow0005 nativeGroup2342 nativeCenter2342 nativeSpeed2342
        (fun _ g => g) 0).map (eval t)).mulVec := by
  obtain ⟨t,hP,hQ,hy,hz,hR⟩ := receiver_zero_native_projected0005
  exact ⟨t,cyclic_completed_row_onto0005 nativeGroup2342 nativeCenter2342 nativeSpeed2342
    (fun _ g => g) 0 t (nativeStartProjection 0) (zPlaceProjection 0) hP hQ hy.le hz.le hR⟩

#print axioms receiver_zero_completed_row0027
end RectangularH3.G29OneTarget
