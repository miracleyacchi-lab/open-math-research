import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Literal
import ResearchVerification.Friedland.SquareH2.ReducedCoverInverse

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
open EvenLiteralCertificate EvenReducedCertificate

private def invArray0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,67,69,71,0,0,0,0,0,0,0,0,0,0,0,0,0,86,88,90,92,0,0,0,0,0,0,0,0,0,0,0,0,0,107,109,111,113,0,0,0,0,0,0,0,0,0,0,0,0,0,128,130,132,134,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,12,13,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0,16,17,18,19,0,0,0,0,0,0,0,0,0,0,0,0,0,20,21,22,23,0,0,0,0,0,0,0,0,0,0,0,0,0,24,25,26,27,0,0,0,0,0,0,0,0,0,0,0,0,0,28,29,30,31,0,0,0,0,0,0,0,0,0,0,0,0,0,32,33,34,35,0,0,0,0,0,0,0,0,0,0,0,0,0,36,37,38,39,0,0,0,0,0,0,0,0,0,0,0,0,0,40,41,42,43,0,0,0,0,0,0,0,0,0,0,0,0,0,44,45,46,47,0,0,0,0,0,0,0,0,0,0,0,0,0,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,66,68,70,72,73,74,75,76,77,78,79,80,81,82,83,84,85,87,89,91,93,94,95,96,97,98,99,100,101,102,103,104,105,106,108,110,112,114,115,116,117,118,119,120,121,122,123,124,125,126,127,129,131,133,135]
private def inv0 (q : Row 17) : Fin 136 :=
  ⟨(invArray0[(rowCode 17 q).val]?.getD 0) % 136,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized0 : normalized literalLayout (literalData 0) 0 69 17 (by decide) := by
  change normalized literalLayout d0 0 69 17 (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers0 : covers (r:=69) (m:=17) literalLayout (literalData 0) 0 (by decide) (by decide) := by
  change covers (r:=69) (m:=17) literalLayout d0 0 (by decide) (by decide)
  apply ReducedCoverInverse.covers_of_inverse literalLayout d0 0 (by decide) (by decide) inv0
  · change ∀ j : Fin 136, active d0.own.size (slope literalLayout d0 0 (by decide : 0 < 69)) (coordAt d0 (by decide : 0 < 17) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin 136, inv0 (coordAt d0 (by decide : 0 < 17) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · intro q
    rcases q with ⟨a,j,l⟩
    revert l
    fin_cases a <;> fin_cases j <;> decide +kernel

#print axioms normalized0
#print axioms covers0
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
