import LiftTwo
import Finite
import CheckBin1728
import CheckBin1800
import CheckBin1000
import CheckBin2048
import CheckBin648
import CheckBin800
import CheckBin900
import CheckBin1296
import CheckBin1331
import CheckBin729
import CheckBin1089
import CheckBin2025
import CheckBin1584

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors ClosedAxes
open _root_.Friedland.Binary

theorem witness1728 : BoundedSquare 12 12 :=
  LiftTwo.bounded 12 12 Ex1728.P 1833 Ex1728.ops (by decide) (by decide) Ex1728.check

theorem witness1800 : BoundedSquare 8 15 :=
  LiftTwo.bounded 8 15 Ex1800.P 1899 Ex1800.ops (by decide) (by decide) Ex1800.check

theorem witness1000 : BoundedSquare 10 10 :=
  LiftTwo.bounded 10 10 Ex1000.P 1075 Ex1000.ops (by decide) (by decide) Ex1000.check

theorem witness2048 : BoundedSquare 8 16 :=
  LiftTwo.bounded 8 16 Ex2048.P 2157 Ex2048.ops (by decide) (by decide) Ex2048.check

theorem witness648 : BoundedSquare 8 9 :=
  LiftTwo.bounded 8 9 Ex648.P 701 Ex648.ops (by decide) (by decide) Ex648.check

theorem witness800 : BoundedSquare 8 10 :=
  LiftTwo.bounded 8 10 Ex800.P 866 Ex800.ops (by decide) (by decide) Ex800.check

theorem witness900 : BoundedSquare 9 10 :=
  LiftTwo.bounded 9 10 Ex900.P 969 Ex900.ops (by decide) (by decide) Ex900.check

theorem witness1296 : BoundedSquare 9 12 :=
  LiftTwo.bounded 9 12 Ex1296.P 1384 Ex1296.ops (by decide) (by decide) Ex1296.check

theorem witness1331 : BoundedSquare 11 11 :=
  LiftTwo.bounded 11 11 Ex1331.P 1418 Ex1331.ops (by decide) (by decide) Ex1331.check

theorem witness729 : BoundedSquare 9 9 :=
  LiftTwo.bounded 9 9 Ex729.P 790 Ex729.ops (by decide) (by decide) Ex729.check

theorem witness1089 : BoundedSquare 9 11 :=
  LiftTwo.bounded 9 11 Ex1089.P 1166 Ex1089.ops (by decide) (by decide) Ex1089.check

theorem witness2025 : BoundedSquare 9 15 :=
  LiftTwo.bounded 9 15 Ex2025.P 2141 Ex2025.ops (by decide) (by decide) Ex2025.check

theorem witness1584 : BoundedSquare 11 12 :=
  LiftTwo.bounded 11 12 Ex1584.P 1679 Ex1584.ops (by decide) (by decide) Ex1584.check

def pending : Array (Fin 107) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,51,52,53,57,60,61,62,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,85,86,87,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106]
def atPending (j : Fin 94) : ℕ × ℕ := item (pending[j.val]?.getD 0)
def Remaining : Prop := ∀ j : Fin 94, BoundedSquare (atPending j).1 (atPending j).2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem locate : ∀ i : Fin 107,
    item i=(12,12) ∨
    item i=(8,15) ∨
    item i=(10,10) ∨
    item i=(8,16) ∨
    item i=(8,9) ∨
    item i=(8,10) ∨
    item i=(9,10) ∨
    item i=(9,12) ∨
    item i=(11,11) ∨
    item i=(9,9) ∨
    item i=(9,11) ∨
    item i=(9,15) ∨
    item i=(11,12) ∨
    ∃ j : Fin 94, atPending j=item i := by decide +kernel

theorem complete (h : Remaining) : H2AnchorEquivalence.H2Exact := by
  apply exact_of_107
  intro i
  change BoundedSquare (item i).1 (item i).2
  rcases locate i with e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · rw [e]; exact witness1728
  · rw [e]; exact witness1800
  · rw [e]; exact witness1000
  · rw [e]; exact witness2048
  · rw [e]; exact witness648
  · rw [e]; exact witness800
  · rw [e]; exact witness900
  · rw [e]; exact witness1296
  · rw [e]; exact witness1331
  · rw [e]; exact witness729
  · rw [e]; exact witness1089
  · rw [e]; exact witness2025
  · rw [e]; exact witness1584
  · obtain ⟨j,he⟩ := e
    rw [← he]
    exact h j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sizes : ∀ i : Fin 94, 8 ≤ (atPending i).1 ∧ (atPending i).1 ≤ (atPending i).2 ∧
    2048 < (atPending i).1*((atPending i).2*(atPending i).2) := by decide +kernel

theorem equivalence : H2AnchorEquivalence.H2Exact ↔ Remaining := by
  refine ⟨?_,complete⟩
  intro h i
  obtain ⟨ha,hm,_⟩ := sizes i
  let a := (atPending i).1
  let m := (atPending i).2
  change 8 ≤ a at ha
  change a ≤ m at hm
  have hmul := Nat.mul_le_mul_right (m-1) (by omega : 2 ≤ a-1)
  have hc : m < (a-1)*(m-1) := by omega
  apply h a m (by omega) hm hc _ (by omega) (by omega) (by omega)
  intro p hp
  have he : a=3 := congrArg Prod.fst hp
  omega
end ResearchVerification.Friedland.SquareH2.Smaller
