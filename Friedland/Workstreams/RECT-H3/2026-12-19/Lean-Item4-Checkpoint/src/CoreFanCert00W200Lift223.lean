import CoreFanCert00W200Prep223
import CoreFanCert00W200Rank
import CoreFanLiftedFrame225

namespace RectangularH3.FortyEight.SmallWide.Certificate00W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem actualLift :
    ∃ F₀ : Matrix (Fin 9 × Fin 1) (Fin 3) ℤ,
      target * F₀ = 0 ∧
      Function.Injective (F₀.map (Int.castRingHom ℂ)).mulVec ∧
      (F₀.map (Int.castRingHom ℂ)).mulVecLin.range =
        (target.map (Int.castRingHom ℂ)).mulVecLin.ker ∧
      Function.Injective ((coreOrderedMatrix151 (k := 6) xInt yInt
        (fun i j d => F₀ (i,j) d) (orderedExtra157 false cols yInt F₀)).map
          (Int.castRingHom ℂ)).mulVec := by
  obtain ⟨hp,hF,hU,hJ,hJ0,hFI⟩ := pilotPreconditions
  obtain ⟨F₀,hA,hM,hR⟩ := stable_bulk_lifts157 xInt yInt target e F false cols
    hp hF J (by decide +kernel) hU hJ hJ0 literalReducedRank
  have hx := core_lifted_frame_exact225 target e F₀ hA hp (by rwa [hM])
  exact ⟨F₀,hA,hx.1,hx.2,hR⟩

#print axioms actualLift
end RectangularH3.FortyEight.SmallWide.Certificate00W200
