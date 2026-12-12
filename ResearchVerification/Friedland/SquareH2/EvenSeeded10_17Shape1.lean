import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Literal
import ResearchVerification.Friedland.SquareH2.ReducedCoverInverse

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
open EvenLiteralCertificate EvenReducedCertificate

private def invArray1 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,82,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,102,104,0,0,0,0,0,0,0,0,0,0,0,0,0,0,120,122,124,0,0,1,0,0,0,0,0,0,0,0,0,0,0,2,3,4,5,0,6,0,0,0,0,0,0,0,0,0,0,0,7,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,12,13,14,0,0,0,0,15,16,0,0,0,0,0,0,0,0,17,18,19,0,0,0,20,0,21,0,0,0,0,0,0,0,0,22,23,24,0,0,0,25,26,0,0,0,0,0,0,0,0,0,27,28,29,0,0,0,0,0,0,0,30,31,0,0,0,0,0,32,33,34,0,0,0,0,0,0,35,0,36,0,0,0,0,0,37,38,39,0,0,0,0,0,0,40,41,0,0,0,0,0,0,42,43,44,0,0,0,0,0,0,0,0,0,0,45,46,0,0,47,48,49,0,0,0,0,0,0,0,0,0,50,0,51,0,0,52,53,54,0,0,0,0,0,0,0,0,0,55,56,0,0,0,57,58,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,61,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,81,83,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,103,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,121,123,125]
private def inv1 (q : Row 17) : Fin 126 :=
  ⟨(invArray1[(rowCode 17 q).val]?.getD 0) % 126,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized1 : normalized literalLayout (literalData 1) 1 69 17 (by decide) := by
  change normalized literalLayout d1 1 69 17 (by decide)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers1 : covers (r:=69) (m:=17) literalLayout (literalData 1) 1 (by decide) (by decide) := by
  change covers (r:=69) (m:=17) literalLayout d1 1 (by decide) (by decide)
  apply ReducedCoverInverse.covers_of_inverse literalLayout d1 1 (by decide) (by decide) inv1
  · change ∀ j : Fin 126, active d1.own.size (slope literalLayout d1 1 (by decide : 0 < 69)) (coordAt d1 (by decide : 0 < 17) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin 126, inv1 (coordAt d1 (by decide : 0 < 17) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · intro q
    rcases q with ⟨a,j,l⟩
    revert l
    fin_cases a <;> fin_cases j <;> decide +kernel

#print axioms normalized1
#print axioms covers1
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
