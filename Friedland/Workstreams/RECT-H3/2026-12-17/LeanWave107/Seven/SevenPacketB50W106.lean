import EarlyCanonicalPurePhysical101
import PrefixPhysical106
namespace RectangularH3.EarlyTransport46.SevenPacket106.B50
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 7) : ℕ := [25,26,26,25,26,26,26].getD i.val 0
def d (i : Fin 7) : Fin 2 := Fin.ofNat 2 ([0,1,0,0,1,1,0].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 7) : ℕ := ([[14, 25, 17, 19, 15, 6, 6],[16, 9, 0, 18, 13, 5, 17]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 7 // d i=j}
abbrev ok (i g : Fin 7) := i≠g ∧ finRotate 7 i≠g
abbrev P0 := Fin 37
def sraw0 (p : P0) : Fin 7 := Fin.ofNat 7 (#[0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,6,6,6,6,6,6,6,6,6].getD p.val 0)
def target0 (p : P0) : Fin 7 := Fin.ofNat 7 (#[3,3,3,3,3,3,3,5,6,0,0,0,0,0,4,4,4,4,5,0,1,1,2,2,2,2,2,6,1,1,1,1,1,1,1,2,4].getD p.val 0)
def size0 (p : P0) : ℕ := #[2,2,3,3,3,3,3,3,3,2,2,2,2,3,3,3,3,3,3,3,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3].getD p.val 0
def sstart0 (p : P0) : ℕ := #[0,2,4,7,10,13,16,19,22,0,2,4,6,8,11,14,17,20,23,0,3,5,7,10,13,16,19,22,0,3,6,9,12,15,18,21,23].getD p.val 0
def tstart0 (p : P0) : ℕ := #[0,2,4,7,10,13,16,0,0,0,2,4,6,8,0,3,6,9,3,11,0,2,0,3,6,9,12,3,4,7,10,13,16,19,22,15,12].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 18
def sraw1 (p : P1) : Fin 7 := Fin.ofNat 7 (#[1,1,1,1,1,1,4,4,4,4,4,4,5,5,5,5,5,5].getD p.val 0)
def target1 (p : P1) : Fin 7 := Fin.ofNat 7 (#[0,0,3,3,4,5,1,1,6,6,6,6,0,0,3,3,4,4].getD p.val 0)
def size1 (p : P1) : ℕ := #[3,5,5,5,3,5,4,5,4,4,4,5,4,4,3,5,5,5].getD p.val 0
def sstart1 (p : P1) : ℕ := #[0,3,8,13,18,21,0,4,9,13,17,21,0,4,8,11,16,21].getD p.val 0
def tstart1 (p : P1) : ℕ := #[0,3,0,5,0,0,0,4,0,4,8,12,8,12,10,13,3,8].getD p.val 0
theorem class1 : ∀ p : P1,d (sraw1 p)=1 := by decide +kernel
def source1 (p : P1) : Owner 1 := ⟨sraw1 p,class1 p⟩
noncomputable def plan1 : PhysicalPacketPlan96 (fun i : Owner 1 => M i.val) (Q 1) (w 1+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size1 source1 target1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def plan : PurePlans98 d M Q w ok := by
  intro j
  refine Fin.cases ?_ ?_ j
  · exact plan0
  · intro i
    exact Fin.cases plan1 (fun q => q.elim0) i
theorem grid : GridSpan 7 50 58 180 := by
  let roster : (Σ i : Fin 7, Fin (M i)) ≃ Fin 180 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  exact grid_of_canonical_pure_physical_plan101 (a:=7) (b:=50) (c:=58) (r:=180) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms grid
end RectangularH3.EarlyTransport46.SevenPacket106.B50
