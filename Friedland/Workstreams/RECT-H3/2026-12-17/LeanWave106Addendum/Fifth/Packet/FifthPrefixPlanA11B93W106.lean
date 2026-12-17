import PrefixPhysical106
import EarlyCanonicalPurePhysical101
open scoped BigOperators
open RectangularH3 RectangularH3.EarlyTransport46 Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
namespace RectangularH3.EarlyTransport46.LayerPacket106.A11B93
def M (i : Fin 11) : ℕ := [47,47,47,47,47,48,47,47,47,47,48].getD i.val 0
def d (i : Fin 11) : Fin 2 := Fin.ofNat 2 ([0,0,0,0,1,1,0,0,0,1,1].getD i.val 0)
def w (j : Fin 2) : ℕ := [1,2].getD j.val 0
def Q (j : Fin 2) (g : Fin 11) : ℕ := ([[6, 87, 21, 36, 0, 8, 2, 57, 41, 44, 27],[15, 0, 30, 23, 44, 10, 17, 12, 20, 19, 0]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 11 // d i=j}
abbrev ok (i g : Fin 11) := i≠g ∧ finRotate 11 i≠g
abbrev P0 := Fin 112
def sraw0 (p : P0) : Fin 11 := Fin.ofNat 11 ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8].getD p.val 0)
def target0 (p : P0) : Fin 11 := Fin.ofNat 11 ([7,7,7,7,7,7,7,7,7,7,7,7,7,7,9,9,5,7,7,8,8,8,8,8,8,8,8,8,8,8,8,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,7,5,7,7,8,9,9,9,9,9,9,9,9,9,9,9,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,9,2,2,2,2,2,3,6,10,10,10,10,10,10,10,10,10,0,0,1,2,3,3,3,3,3,3,3,3,3,3,3,7].getD p.val 0)
def size0 (p : P0) : ℕ := [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 40
def sraw1 (p : P1) : Fin 11 := Fin.ofNat 11 ([4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10].getD p.val 0)
def target1 (p : P1) : Fin 11 := Fin.ofNat 11 ([0,0,0,3,3,7,8,8,8,8,3,3,3,4,4,4,4,4,7,9,2,2,2,2,2,2,4,6,6,6,4,4,4,5,5,6,7,9,9,9].getD p.val 0)
def size1 (p : P1) : ℕ := [5,5,5,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,4,4,5,5,5,5,5,5,4,4,4,5,5,5,5,5,5,4,4,5,5,5].getD p.val 0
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
end RectangularH3.EarlyTransport46.LayerPacket106.A11B93
