import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Literal
import ResearchVerification.Friedland.SquareH2.ReducedCoverInverse

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
open EvenLiteralCertificate EvenReducedCertificate

private def invArray2 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,72,74,76,0,0,0,0,0,0,0,0,0,0,0,0,0,0,92,94,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,112,114,116,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,3,4,5,0,6,0,0,0,0,0,0,0,0,0,0,0,7,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,12,13,14,0,0,0,0,15,16,0,0,0,0,0,0,0,0,17,18,19,0,0,0,20,0,21,0,0,0,0,0,0,0,0,22,23,24,0,0,0,25,26,0,0,0,0,0,0,0,0,0,27,28,29,0,0,0,0,0,0,0,30,0,0,0,0,0,0,31,32,33,0,0,0,0,0,0,34,0,0,0,0,0,0,0,35,36,37,0,0,0,0,0,0,0,0,0,38,0,0,0,0,39,40,41,0,0,0,0,0,0,0,0,42,0,0,0,0,0,43,44,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,46,47,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49,50,51,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,53,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,73,75,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,93,95,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,113,115,117]
private def inv2 (q : Row 17) : Fin 118 :=
  ⟨(invArray2[(rowCode 17 q).val]?.getD 0) % 118,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized2 : normalized literalLayout (literalData 2) 2 69 17 (by decide) := by
  change normalized literalLayout d2 2 69 17 (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers2 : covers (r:=69) (m:=17) literalLayout (literalData 2) 2 (by decide) (by decide) := by
  change covers (r:=69) (m:=17) literalLayout d2 2 (by decide) (by decide)
  apply ReducedCoverInverse.covers_of_inverse literalLayout d2 2 (by decide) (by decide) inv2
  · change ∀ j : Fin 118, active d2.own.size (slope literalLayout d2 2 (by decide : 0 < 69)) (coordAt d2 (by decide : 0 < 17) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin 118, inv2 (coordAt d2 (by decide : 0 < 17) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · intro q
    rcases q with ⟨a,j,l⟩
    revert l
    fin_cases a <;> fin_cases j <;> decide +kernel

#print axioms normalized2
#print axioms covers2
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
