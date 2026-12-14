import Windows
import CheckBin2197

namespace ResearchVerification.Friedland.SquareH2.Further
open SquareWidthAnchors _root_.Friedland.Binary

theorem big2197 : BoundedSquare 13 13 :=
  LiftTwo.bounded 13 13 Ex2197.P 2320 Ex2197.ops (by decide) (by decide) Ex2197.check

def idxs : Array (Fin 94) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93]
def shape (j : Fin 93) := Smaller.atPending (idxs[j.val]?.getD 0)
def Left : Prop := ∀ j : Fin 93, BoundedSquare (shape j).1 (shape j).2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem locate : ∀ i : Fin 94,
    Smaller.atPending i=(13,13) ∨
    ∃ j : Fin 93, shape j=Smaller.atPending i := by decide +kernel

theorem iff_left : H2AnchorEquivalence.H2Exact ↔ Left := by
  rw [Smaller.equivalence]
  refine ⟨fun h j => h (idxs[j.val]?.getD 0),?_⟩
  intro h i
  rcases locate i with e|e
  · rw [e]; exact big2197
  · obtain ⟨j,he⟩ := e
    rw [← he]
    exact h j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem remaining_size : ∀ j : Fin 93,
    2197 < (shape j).1*((shape j).2*(shape j).2) := by decide +kernel
end ResearchVerification.Friedland.SquareH2.Further
