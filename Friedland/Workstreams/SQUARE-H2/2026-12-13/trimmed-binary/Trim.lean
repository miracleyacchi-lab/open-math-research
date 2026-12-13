import Further
import MaskedLift
import Diag2352
import Diag2475
import Diag2548

namespace ResearchVerification.Friedland.SquareH2.Trim
open SquareWidthAnchors _root_.Friedland.Binary

theorem rank2352 : BoundedSquare 12 14 :=
  LiftTwo.of_trim 12 14 Diag2352.P 50 Diag2352.tail 1998 Diag2352.ops
    (by decide) (by decide) Diag2352.check

theorem rank2475 : BoundedSquare 11 15 :=
  LiftTwo.of_trim 11 15 Diag2475.P 53 Diag2475.tail 2160 Diag2475.ops
    (by decide) (by decide) Diag2475.check

theorem rank2548 : BoundedSquare 13 14 :=
  LiftTwo.of_trim 13 14 Diag2548.P 53 Diag2548.tail 2153 Diag2548.ops
    (by decide) (by decide) Diag2548.check

def indices : Array (Fin 93) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,83,84,85,86,87,88,89,90,91,92]
def pair (j : Fin 90) := Further.shape (indices[j.val]?.getD 0)
def Left : Prop := ∀ j : Fin 90, BoundedSquare (pair j).1 (pair j).2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem locate : ∀ i : Fin 93,
    Further.shape i=(12,14) ∨
    Further.shape i=(11,15) ∨
    Further.shape i=(13,14) ∨
    ∃ j : Fin 90, pair j=Further.shape i := by decide +kernel

theorem iff_left : H2AnchorEquivalence.H2Exact ↔ Left := by
  rw [Further.iff_left]
  refine ⟨fun h j => h (indices[j.val]?.getD 0),?_⟩
  intro h i
  rcases locate i with e|e|e|e
  · rw [e]; exact rank2352
  · rw [e]; exact rank2475
  · rw [e]; exact rank2548
  · obtain ⟨j,he⟩ := e
    rw [← he]
    exact h j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem remaining_size : ∀ j : Fin 90,
    2560 ≤ (pair j).1*((pair j).2*(pair j).2) := by decide +kernel

end ResearchVerification.Friedland.SquareH2.Trim
