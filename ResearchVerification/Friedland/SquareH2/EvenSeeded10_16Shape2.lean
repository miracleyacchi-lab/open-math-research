import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.ReducedCoverInverse

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate

private def inverseArray2 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,72,74,0,0,0,0,0,0,0,0,0,0,0,0,0,89,91,93,0,0,0,0,0,0,0,0,0,0,0,0,0,108,110,112,0,0,1,0,0,0,0,0,0,0,0,0,0,2,3,4,5,0,6,0,0,0,0,0,0,0,0,0,0,7,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,12,13,14,0,0,0,0,15,16,0,0,0,0,0,0,0,17,18,19,0,0,0,20,0,21,0,0,0,0,0,0,0,22,23,24,0,0,0,25,26,0,0,0,0,0,0,0,0,27,28,29,0,0,0,0,0,0,0,30,31,0,0,0,0,32,33,34,0,0,0,0,0,0,35,0,36,0,0,0,0,37,38,39,0,0,0,0,0,0,40,41,0,0,0,0,0,42,43,44,0,0,0,0,0,0,0,0,0,0,0,0,0,45,46,47,0,0,0,0,0,0,0,0,0,0,0,0,0,48,49,50,0,0,0,0,0,0,0,0,0,0,0,0,0,51,52,53,0,0,0,0,0,0,0,0,0,0,0,0,0,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,71,73,75,76,77,78,79,80,81,82,83,84,85,86,87,88,90,92,94,95,96,97,98,99,100,101,102,103,104,105,106,107,109,111,113]
private def inv2 (q : Row 16) : Fin 114 :=
  ⟨(inverseArray2[(rowCode 16 q).val]?.getD 0) % 114,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : EvenReducedCertificate.normalized
    (layout plan) (data 2) 2 64 16 (by decide) := by
  rw [layout_eq]
  change EvenReducedCertificate.normalized literalLayout d2 2 64 16 (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : EvenReducedCertificate.covers (r:=64) (m:=16)
    (layout plan) (data 2) 2 (by decide) (by decide) := by
  rw [layout_eq]
  change EvenReducedCertificate.covers (r:=64) (m:=16)
    literalLayout d2 2 (by decide) (by decide)
  apply ReducedCoverInverse.covers_of_inverse literalLayout d2 2
    (by decide) (by decide) inv2
  · change ∀ j : Fin 114, active d2.own.size (slope literalLayout d2 2 (by decide : 0 < 64)) (coordAt d2 (by decide : 0 < 16) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin 114, inv2 (coordAt d2 (by decide : 0 < 16) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · intro q
    rcases q with ⟨a,j,l⟩
    revert l
    fin_cases a <;> fin_cases j <;> decide +kernel

#print axioms normalized2
#print axioms covers2
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
