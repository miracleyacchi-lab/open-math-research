import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Literal
import ResearchVerification.Friedland.SquareH2.ReducedCoverInverse

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
open EvenLiteralCertificate EvenReducedCertificate

private def invArray3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,66,68,0,0,0,0,0,0,0,0,0,0,0,0,0,0,84,86,88,0,0,0,0,0,0,0,0,0,0,0,0,0,0,104,106,108,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,5,6,7,0,0,0,8,0,0,0,0,0,0,0,0,0,0,9,10,11,0,0,12,0,0,0,0,0,0,0,0,0,0,0,13,14,15,0,0,0,0,0,16,0,0,0,0,0,0,0,0,17,18,19,0,0,0,0,20,0,0,0,0,0,0,0,0,0,21,22,23,0,0,0,0,0,0,0,24,0,0,0,0,0,0,25,26,27,0,0,0,0,0,0,28,0,0,0,0,0,0,0,29,30,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,33,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,36,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,39,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,42,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,45,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,85,87,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,105,107,109]
private def inv3 (q : Row 17) : Fin 110 :=
  ⟨(invArray3[(rowCode 17 q).val]?.getD 0) % 110,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized3 : normalized literalLayout (literalData 3) 3 69 17 (by decide) := by
  change normalized literalLayout d3 3 69 17 (by decide)
  intro j
  fin_cases j <;> decide +kernel

private def slopes3 : Fin 17 → ℤ := fun j =>
  (#[795,795,58,58,473,473,245,245,901,577,887,683,855,661,0,0,0] : Array ℤ)[j.val]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slopes_eq3 : slope literalLayout d3 3 (by decide : 0 < 69) = slopes3 := by
  funext j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers3 : covers (r:=69) (m:=17) literalLayout (literalData 3) 3 (by decide) (by decide) := by
  change covers (r:=69) (m:=17) literalLayout d3 3 (by decide) (by decide)
  apply ReducedCoverInverse.covers_of_inverse literalLayout d3 3 (by decide) (by decide) inv3
  · rw [slopes_eq3]
    change ∀ j : Fin 110, active 14 slopes3 (coordAt d3 (by decide : 0 < 17) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin 110, inv3 (coordAt d3 (by decide : 0 < 17) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · rw [slopes_eq3]
    intro q
    rcases q with ⟨a,j,l⟩
    revert l
    fin_cases a <;> fin_cases j <;> decide +kernel

#print axioms normalized3
#print axioms covers3
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
