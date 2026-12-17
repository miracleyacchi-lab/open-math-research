import EarlyPureSlotLists98
import ThirdPhysicalTable105
namespace RectangularH3.EarlyTransport46.FivePacket106.B59
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 5) : ℕ := [30,30,30,30,31].getD i.val 0
def d (i : Fin 5) : Fin 2 := Fin.ofNat 2 ([0,0,0,1,1].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 5) : ℕ := ([[26, 4, 2, 34, 24],[0, 25, 26, 10, 0]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 5 // d i=j}
abbrev ok (i g : Fin 5) := i≠g ∧ finRotate 5 i≠g
abbrev P0 := Fin 33
def sraw0 (p : P0) : Fin 5 := Fin.ofNat 5 ([0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2].getD p.val 0)
def target0 (p : P0) : Fin 5 := Fin.ofNat 5 ([2,3,3,3,3,3,3,4,4,4,4,0,0,0,0,3,3,3,3,3,3,3,0,0,0,0,0,1,1,4,4,4,4].getD p.val 0)
def size0 (p : P0) : ℕ := [2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,2,2,2,3,3,3,3,2,3,3,3,3,2,2,3,3,3,3].getD p.val 0
def sstart0 (p : P0) : ℕ := [0,2,4,6,9,12,15,18,21,24,27,0,3,6,9,12,14,16,18,21,24,27,0,2,5,8,11,14,16,18,21,24,27].getD p.val 0
def tstart0 (p : P0) : ℕ := [0,0,2,4,7,10,13,0,3,6,9,0,3,6,9,16,18,20,22,25,28,31,12,14,17,20,23,0,2,12,15,18,21].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfTable105 _ _ _ _ size0 sstart0 tstart0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 16
def sraw1 (p : P1) : Fin 5 := Fin.ofNat 5 ([3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4].getD p.val 0)
def target1 (p : P1) : Fin 5 := Fin.ofNat 5 ([1,1,1,1,1,2,2,2,1,1,2,2,2,2,3,3].getD p.val 0)
def size1 (p : P1) : ℕ := [3,3,4,4,5,3,3,5,3,3,3,4,4,4,5,5].getD p.val 0
def sstart1 (p : P1) : ℕ := [0,3,6,10,14,19,22,25,0,3,6,9,13,17,21,26].getD p.val 0
def tstart1 (p : P1) : ℕ := [0,3,6,10,14,0,3,6,19,22,11,14,18,22,0,5].getD p.val 0
theorem class1 : ∀ p : P1,d (sraw1 p)=1 := by decide +kernel
def source1 (p : P1) : Owner 1 := ⟨sraw1 p,class1 p⟩
noncomputable def plan1 : PhysicalPacketPlan96 (fun i : Owner 1 => M i.val) (Q 1) (w 1+1) (fun i g => ok i.val g) :=
  physicalPlanOfTable105 _ _ _ _ size1 sstart1 tstart1 source1 target1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def plan : PurePlans98 d M Q w ok := by
  intro j
  refine Fin.cases ?_ ?_ j
  · exact plan0
  · intro i
    exact Fin.cases plan1 (fun q => q.elim0) i
end RectangularH3.EarlyTransport46.FivePacket106.B59
