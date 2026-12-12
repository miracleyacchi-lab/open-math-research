import ResearchVerification.Friedland.SquareH2.EvenSeeded10_17Literal
import ResearchVerification.Friedland.SquareH2.ReducedCoverInverse

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
open EvenLiteralCertificate EvenReducedCertificate

private def invArray4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,58,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,78,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,98,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,13,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,19,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,22,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,25,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,28,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,31,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,34,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,37,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,59,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,77,79,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,97,99,101]
private def inv4 (q : Row 17) : Fin 102 :=
  ⟨(invArray4[(rowCode 17 q).val]?.getD 0) % 102,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized4 : normalized literalLayout (literalData 4) 4 69 17 (by decide) := by
  change normalized literalLayout d4 4 69 17 (by decide)
  intro j
  fin_cases j <;> decide +kernel

private def slopes4 : Fin 17 → ℤ := fun j =>
  (#[149,320,750,10,223,137,610,700,677,747,71,990,436,661,0,0,0] : Array ℤ)[j.val]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slopes_eq4 : slope literalLayout d4 4 (by decide : 0 < 69) = slopes4 := by
  funext j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers4 : covers (r:=69) (m:=17) literalLayout (literalData 4) 4 (by decide) (by decide) := by
  change covers (r:=69) (m:=17) literalLayout d4 4 (by decide) (by decide)
  apply ReducedCoverInverse.covers_of_inverse literalLayout d4 4 (by decide) (by decide) inv4
  · rw [slopes_eq4]
    change ∀ j : Fin 102, active 14 slopes4 (coordAt d4 (by decide : 0 < 17) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin 102, inv4 (coordAt d4 (by decide : 0 < 17) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · rw [slopes_eq4]
    intro q
    rcases q with ⟨a,j,l⟩
    revert l
    fin_cases a <;> fin_cases j <;> decide +kernel

#print axioms normalized4
#print axioms covers4
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
