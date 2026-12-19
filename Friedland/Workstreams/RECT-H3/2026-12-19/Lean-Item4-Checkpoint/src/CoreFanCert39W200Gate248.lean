import CoreFanCert39W200Prep248
import CoreFanLiftedFrame225
import CoreFanIntegralGate254

namespace RectangularH3.FortyEight.SmallWide.Certificate39W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem actualLift248 (hRank : Function.Injective reduced.mulVec) :
    ∃ F₀ : Matrix (Fin 17 × Fin 3) (Fin 19) ℤ,
      (F₀.map (Int.castRingHom ℂ)).mulVecLin.range =
        (target.map (Int.castRingHom ℂ)).mulVecLin.ker ∧ Function.Injective ((coreOrderedMatrix151 (k := 9) xInt yInt (fun i j d => F₀ (i,j) d) (orderedExtra157 true cols yInt F₀)).map (Int.castRingHom ℂ)).mulVec := by
  obtain ⟨hp,hF,hU,hJ,hJ0,hFI⟩ := preconditions248
  obtain ⟨F₀,hA,hM,hR⟩ := stable_bulk_lifts157 xInt yInt target e F true cols
    hp hF J (by decide +kernel) hU hJ hJ0 hRank
  have hL := core_lifted_frame_exact225 target e F₀ hA hp (by rwa [hM])
  exact ⟨F₀,hL.2,hR⟩

set_option maxHeartbeats 1800000 in
theorem gate248 (hRank : Function.Injective reduced.mulVec) : fanRankGate234 ⟨17,9,3,19,3,19,true⟩ := by
  obtain ⟨F₀,hK,hR⟩ := actualLift248 hRank
  have hp := core_pivot_nonzero_of_mod223 target e preconditions248.1
  have ex : xInt=xtInt := by
    funext i j
    revert i j
    decide +kernel
  have ey : yInt=ytInt := by
    funext i j
    revert i j
    decide +kernel
  have cx : cols=id := by
    funext j
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  change fanDiagGate234 17 9 3 19
  refine fan_diag_integral254 (p:=17) (k:=9) (n:=3) (H:=19)
    xInt yInt F₀ cols cx (by decide) ?_ ?_ hR
  · rw [ex,ey]
    exact hp
  · rw [ex,ey]
    exact hK

#print axioms gate248
end RectangularH3.FortyEight.SmallWide.Certificate39W200
