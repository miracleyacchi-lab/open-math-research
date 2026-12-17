import PrefixPhysical106
import EarlyCanonicalPurePhysical101
open scoped BigOperators
open RectangularH3 RectangularH3.EarlyTransport46 Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
namespace RectangularH3.EarlyTransport46.LayerPacket106.A12B44
def M (i : Fin 12) : ℕ := [22,23,23,22,23,23,22,23,23,22,23,23].getD i.val 0
def d (i : Fin 12) : Fin 2 := Fin.ofNat 2 ([0,1,0,0,1,0,0,1,0,0,1,0].getD i.val 0)
def w (j : Fin 2) : ℕ := [1,2].getD j.val 0
def Q (j : Fin 2) (g : Fin 12) : ℕ := ([[21, 6, 0, 27, 34, 0, 32, 15, 11, 0, 34, 0],[9, 10, 10, 10, 0, 10, 3, 10, 0, 20, 0, 10]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 12 // d i=j}
abbrev ok (i g : Fin 12) := i≠g ∧ finRotate 12 i≠g
abbrev P0 := Fin 64
def sraw0 (p : P0) : Fin 12 := Fin.ofNat 12 ([0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,11,11,11,11,11,11,11,11].getD p.val 0)
def target0 (p : P0) : Fin 12 := Fin.ofNat 12 ([3,3,7,7,10,10,10,10,4,4,4,4,4,4,4,7,7,7,10,10,10,10,10,10,0,0,0,0,0,0,0,10,3,3,3,3,3,3,4,4,6,6,6,6,6,6,6,7,4,4,4,7,8,8,8,8,1,1,3,6,6,6,6,10].getD p.val 0)
def size0 (p : P0) : ℕ := [3,3,2,2,3,3,3,3,3,3,3,3,3,3,3,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,2,2,2,3,3,3,3,3,3,3,3,3,3,2,2,3,3,3,3,3,3,3,3,3,3,2].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 20
def sraw1 (p : P1) : Fin 12 := Fin.ofNat 12 ([1,1,1,1,1,4,4,4,4,4,7,7,7,7,7,10,10,10,10,10].getD p.val 0)
def target1 (p : P1) : Fin 12 := Fin.ofNat 12 ([7,9,9,11,11,0,2,2,9,9,1,1,3,3,6,0,5,5,7,9].getD p.val 0)
def size1 (p : P1) : ℕ := [5,4,4,5,5,4,5,5,4,5,5,5,5,5,3,5,5,5,5,3].getD p.val 0
theorem class1 : ∀ p : P1,d (sraw1 p)=1 := by decide +kernel
def source1 (p : P1) : Owner 1 := ⟨sraw1 p,class1 p⟩
noncomputable def plan1 : PhysicalPacketPlan96 (fun i : Owner 1 => M i.val) (Q 1) (w 1+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size1 source1 target1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def plan : PurePlans98 d M Q w ok := by
  intro j
  refine Fin.cases plan0 ?_ j
  intro j
  refine Fin.cases plan1 ?_ j
  intro j
  exact j.elim0
#print axioms plan
end RectangularH3.EarlyTransport46.LayerPacket106.A12B44
