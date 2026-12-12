import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.ReducedCoverInverse

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate

private def inverseArray3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,66,68,0,0,0,0,0,0,0,0,0,0,0,0,0,83,85,87,0,0,0,0,0,0,0,0,0,0,0,0,0,102,104,106,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0,5,6,7,0,0,0,8,0,0,0,0,0,0,0,0,0,9,10,11,0,0,12,0,0,0,0,0,0,0,0,0,0,13,14,15,0,0,0,0,0,16,0,0,0,0,0,0,0,17,18,19,0,0,0,0,20,0,0,0,0,0,0,0,0,21,22,23,0,0,0,0,0,0,0,24,0,0,0,0,0,25,26,27,0,0,0,0,0,0,28,0,0,0,0,0,0,29,30,31,0,0,0,0,0,0,0,0,0,32,0,0,0,33,34,35,0,0,0,0,0,0,0,0,36,0,0,0,0,37,38,39,0,0,0,0,0,0,0,0,0,0,0,40,0,41,42,43,0,0,0,0,0,0,0,0,0,0,44,0,0,45,46,47,0,0,0,0,0,0,0,0,0,0,0,0,0,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,69,70,71,72,73,74,75,76,77,78,79,80,81,82,84,86,88,89,90,91,92,93,94,95,96,97,98,99,100,101,103,105,107]
private def inv3 (q : Row 16) : Fin 108 :=
  ⟨(inverseArray3[(rowCode 16 q).val]?.getD 0) % 108,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized3 : EvenReducedCertificate.normalized
    (layout plan) (data 3) 3 64 16 (by decide) := by
  rw [layout_eq]
  change EvenReducedCertificate.normalized literalLayout d3 3 64 16 (by decide)
  intro j
  fin_cases j <;> decide +kernel

private def slopes3 : Fin 16 → ℤ := fun j =>
  (#[750,750,662,662,983,983,307,307,457,457,288,288,387,0,0,0] : Array ℤ)[j.val]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slopes_eq3 : slope literalLayout d3 3 (by decide : 0 < 64) = slopes3 := by
  funext j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers3 : EvenReducedCertificate.covers (r:=64) (m:=16)
    (layout plan) (data 3) 3 (by decide) (by decide) := by
  rw [layout_eq]
  change EvenReducedCertificate.covers (r:=64) (m:=16)
    literalLayout d3 3 (by decide) (by decide)
  apply ReducedCoverInverse.covers_of_inverse literalLayout d3 3
    (by decide) (by decide) inv3
  · rw [slopes_eq3]
    change ∀ j : Fin 108, active 13 slopes3 (coordAt d3 (by decide : 0 < 16) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin 108, inv3 (coordAt d3 (by decide : 0 < 16) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · rw [slopes_eq3]
    intro q
    rcases q with ⟨a,j,l⟩
    revert l
    fin_cases a <;> fin_cases j <;> decide +kernel

#print axioms normalized3
#print axioms covers3
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
