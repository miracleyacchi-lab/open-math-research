import PrefixPhysical106
import EarlyCanonicalPurePhysical101
open scoped BigOperators
open RectangularH3 RectangularH3.EarlyTransport46 Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
namespace RectangularH3.EarlyTransport46.LayerPacket106.A11B94
def M (i : Fin 11) : ℕ := [47,48,48,47,48,48,48,47,48,48,48].getD i.val 0
def d (i : Fin 11) : Fin 2 := Fin.ofNat 2 ([0,1,0,0,1,1,0,0,1,1,0].getD i.val 0)
def w (j : Fin 2) : ℕ := [1,2].getD j.val 0
def Q (j : Fin 2) (g : Fin 11) : ℕ := ([[9, 2, 3, 81, 10, 40, 48, 17, 43, 0, 32],[40, 53, 25, 3, 39, 0, 0, 38, 26, 16, 0]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 11 // d i=j}
abbrev ok (i g : Fin 11) := i≠g ∧ finRotate 11 i≠g
abbrev P0 := Fin 105
def sraw0 (p : P0) : Fin 11 := Fin.ofNat 11 ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10].getD p.val 0)
def target0 (p : P0) : Fin 11 := Fin.ofNat 11 ([2,3,4,7,7,8,8,8,8,8,8,8,8,8,8,8,8,0,4,6,6,6,6,6,6,6,6,6,6,6,7,10,10,10,10,0,1,6,6,6,6,7,7,7,8,10,10,10,10,10,10,10,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,10,0,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,3,3,3,3,3,3,3,3,3,3,3,3,3,4,7,8,8].getD p.val 0)
def size0 (p : P0) : ℕ := [3,2,2,2,3,2,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,2,2,2,2,2,2,2,3,3,3,3,2,3,3,2,3,3,3,3,3,3,3,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,2,3,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,2,2,3,3].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 52
def sraw1 (p : P1) : Fin 11 := Fin.ofNat 11 ([1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9,9].getD p.val 0)
def target1 (p : P1) : Fin 11 := Fin.ofNat 11 ([4,4,4,4,4,4,4,4,8,9,9,7,7,7,7,7,7,8,8,8,9,9,1,1,1,1,1,1,1,4,7,7,0,0,0,0,0,0,1,1,1,3,0,0,1,2,2,2,2,2,8,8].getD p.val 0)
def size1 (p : P1) : ℕ := [3,3,3,5,5,5,5,5,4,5,5,5,5,5,5,5,5,4,4,4,3,3,5,5,5,5,5,5,5,5,4,4,5,5,5,5,5,5,5,5,5,3,5,5,3,5,5,5,5,5,5,5].getD p.val 0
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
end RectangularH3.EarlyTransport46.LayerPacket106.A11B94
