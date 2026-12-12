import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.ReducedCoverInverse

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate

private def inverseArray0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,62,64,66,0,0,0,0,0,0,0,0,0,0,0,0,80,82,84,86,0,0,0,0,0,0,0,0,0,0,0,0,100,102,104,106,0,0,0,0,0,0,0,0,0,0,0,0,120,122,124,126,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0,0,0,16,17,18,19,0,0,0,0,0,0,0,0,0,0,0,0,20,21,22,23,0,0,0,0,0,0,0,0,0,0,0,0,24,25,26,27,0,0,0,0,0,0,0,0,0,0,0,0,28,29,30,31,0,0,0,0,0,0,0,0,0,0,0,0,32,33,34,35,0,0,0,0,0,0,0,0,0,0,0,0,36,37,38,39,0,0,0,0,0,0,0,0,0,0,0,0,40,41,42,43,0,0,0,0,0,0,0,0,0,0,0,0,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,63,65,67,68,69,70,71,72,73,74,75,76,77,78,79,81,83,85,87,88,89,90,91,92,93,94,95,96,97,98,99,101,103,105,107,108,109,110,111,112,113,114,115,116,117,118,119,121,123,125,127]
private def inv0 (q : Row 16) : Fin 128 :=
  ⟨(inverseArray0[(rowCode 16 q).val]?.getD 0) % 128,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : EvenReducedCertificate.normalized
    (layout plan) (data 0) 0 64 16 (by decide) := by
  rw [layout_eq]
  change EvenReducedCertificate.normalized literalLayout d0 0 64 16 (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : EvenReducedCertificate.covers (r:=64) (m:=16)
    (layout plan) (data 0) 0 (by decide) (by decide) := by
  rw [layout_eq]
  change EvenReducedCertificate.covers (r:=64) (m:=16)
    literalLayout d0 0 (by decide) (by decide)
  apply ReducedCoverInverse.covers_of_inverse literalLayout d0 0
    (by decide) (by decide) inv0
  · change ∀ j : Fin 128, active d0.own.size (slope literalLayout d0 0 (by decide : 0 < 64)) (coordAt d0 (by decide : 0 < 16) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin 128, inv0 (coordAt d0 (by decide : 0 < 16) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · intro q
    rcases q with ⟨a,j,l⟩
    revert l
    fin_cases a <;> fin_cases j <;> decide +kernel

#print axioms normalized0
#print axioms covers0
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
