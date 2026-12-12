import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16FastLayout
import ResearchVerification.Friedland.SquareH2.ReducedCoverInverse

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
open EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate

private def inverseArray4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,60,62,0,0,0,0,0,0,0,0,0,0,0,0,0,77,79,81,0,0,0,0,0,0,0,0,0,0,0,0,0,96,98,100,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0,5,6,7,0,0,0,8,0,0,0,0,0,0,0,0,0,9,10,11,0,0,12,0,0,0,0,0,0,0,0,0,0,13,14,15,0,0,0,0,0,16,0,0,0,0,0,0,0,17,18,19,0,0,0,0,20,0,0,0,0,0,0,0,0,21,22,23,0,0,0,0,0,0,0,0,0,0,0,0,0,24,25,26,0,0,0,0,0,0,0,0,0,0,0,0,0,27,28,29,0,0,0,0,0,0,0,0,0,0,0,0,0,30,31,32,0,0,0,0,0,0,0,0,0,0,0,0,0,33,34,35,0,0,0,0,0,0,0,0,0,0,0,0,0,36,37,38,0,0,0,0,0,0,0,0,0,0,0,0,0,39,40,41,0,0,0,0,0,0,0,0,0,0,0,0,0,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,59,61,63,64,65,66,67,68,69,70,71,72,73,74,75,76,78,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,97,99,101]
private def inv4 (q : Row 16) : Fin 102 :=
  ⟨(inverseArray4[(rowCode 16 q).val]?.getD 0) % 102,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized4 : EvenReducedCertificate.normalized
    (layout plan) (data 4) 4 64 16 (by decide) := by
  rw [layout_eq]
  change EvenReducedCertificate.normalized literalLayout d4 4 64 16 (by decide)
  intro j
  fin_cases j <;> decide +kernel

private def slopes4 : Fin 16 → ℤ := fun j =>
  (#[374,374,399,399,610,610,983,640,496,230,435,737,608,0,0,0] : Array ℤ)[j.val]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slopes_eq4 : slope literalLayout d4 4 (by decide : 0 < 64) = slopes4 := by
  funext j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem covers4 : EvenReducedCertificate.covers (r:=64) (m:=16)
    (layout plan) (data 4) 4 (by decide) (by decide) := by
  rw [layout_eq]
  change EvenReducedCertificate.covers (r:=64) (m:=16)
    literalLayout d4 4 (by decide) (by decide)
  apply ReducedCoverInverse.covers_of_inverse literalLayout d4 4
    (by decide) (by decide) inv4
  · rw [slopes_eq4]
    change ∀ j : Fin 102, active 13 slopes4 (coordAt d4 (by decide : 0 < 16) j)
    intro j
    fin_cases j <;> decide +kernel
  · change ∀ j : Fin 102, inv4 (coordAt d4 (by decide : 0 < 16) j) = j
    intro j
    fin_cases j <;> decide +kernel
  · rw [slopes_eq4]
    intro q
    rcases q with ⟨a,j,l⟩
    revert l
    fin_cases a <;> fin_cases j <;> decide +kernel

#print axioms normalized4
#print axioms covers4
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
