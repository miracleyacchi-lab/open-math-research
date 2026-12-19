import CoreFanCert42W200Prep248
import CoreFanLiftedFrame225
import CoreFanIntegralGate254

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem actualLift248 (hRank : Function.Injective reduced.mulVec) :
    ∃ F₀ : Matrix (Fin 17 × Fin 2) (Fin 13) ℤ,
      (F₀.map (Int.castRingHom ℂ)).mulVecLin.range =
        (target.map (Int.castRingHom ℂ)).mulVecLin.ker ∧ Function.Injective ((coreOrderedMatrix151 (k := 9) xInt yInt (fun i j d => F₀ (i,j) d) (orderedExtra157 false cols yInt F₀)).map (Int.castRingHom ℂ)).mulVec := by
  obtain ⟨hp,hF,hU,hJ,hJ0,hFI⟩ := preconditions248
  obtain ⟨F₀,hA,hM,hR⟩ := stable_bulk_lifts157 xInt yInt target e F false cols
    hp hF J (by decide +kernel) hU hJ hJ0 hRank
  have hL := core_lifted_frame_exact225 target e F₀ hA hp (by rwa [hM])
  exact ⟨F₀,hL.2,hR⟩

set_option maxHeartbeats 1800000 in
theorem gate248 (hRank : Function.Injective reduced.mulVec) : fanRankGate234 ⟨17,9,2,13,2,13,false⟩ := by
  obtain ⟨F₀,hK,hR⟩ := actualLift248 hRank
  have hp := core_pivot_nonzero_of_mod223 target e preconditions248.1
  change fanCrossGate234 17 9 2 13 2 13
  exact fan_cross_integral254 (p:=17) (k:=9) (n:=2) (H:=13) (m:=2) (G:=13)
    xInt yInt xtInt ytInt F₀ cols (by decide) hp hK hR

#print axioms gate248
end RectangularH3.FortyEight.SmallWide.Certificate42W200
