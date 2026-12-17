import EarlyCanonicalPurePhysical101
import PrefixPhysical106
namespace RectangularH3.EarlyTransport46.SevenPacket106.B114
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 7) : ℕ := [57,58,58,57,58,58,58].getD i.val 0
def d (i : Fin 7) : Fin 2 := Fin.ofNat 2 ([0,1,0,0,1,1,0].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 7) : ℕ := ([[54, 77, 24, 14, 13, 48, 0],[28, 14, 12, 50, 45, 0, 25]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 7 // d i=j}
abbrev ok (i g : Fin 7) := i≠g ∧ finRotate 7 i≠g
abbrev P0 := Fin 78
def sraw0 (p : P0) : Fin 7 := Fin.ofNat 7 (#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6].getD p.val 0)
def target0 (p : P0) : Fin 7 := Fin.ofNat 7 (#[4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,3].getD p.val 0)
def size0 (p : P0) : ℕ := #[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3].getD p.val 0
def sstart0 (p : P0) : ℕ := #[0,3,6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54,0,3,6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54,56,0,3,6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54,0,2,5,8,11,14,17,20,23,26,29,32,35,38,41,44,46,49,52,55].getD p.val 0
def tstart0 (p : P0) : ℕ := #[0,3,6,0,3,6,9,12,15,18,21,24,27,30,33,36,39,42,45,0,3,6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,9,11,0,3,6,9,12,15,18,21,24,27,30,0,3,6,9,12,15,18,21,33,35,38,41,44,47,50,53,56,59,62,65,68,71,74,0,2,5,8,11].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 36
def sraw1 (p : P1) : Fin 7 := Fin.ofNat 7 (#[1,1,1,1,1,1,1,1,1,1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5].getD p.val 0)
def target1 (p : P1) : Fin 7 := Fin.ofNat 7 (#[0,0,3,3,3,3,3,3,3,3,3,3,0,0,0,1,1,2,2,6,6,6,6,6,0,1,2,4,4,4,4,4,4,4,4,4].getD p.val 0)
def size1 (p : P1) : ℕ := #[4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,4,5,5,5,5,5,5,4,4,5,5,5,5,5,5,5,5,5].getD p.val 0
def sstart1 (p : P1) : ℕ := #[0,4,8,13,18,23,28,33,38,43,48,53,0,5,10,15,20,25,29,33,38,43,48,53,0,5,9,13,18,23,28,33,38,43,48,53].getD p.val 0
def tstart1 (p : P1) : ℕ := #[0,4,0,5,10,15,20,25,30,35,40,45,8,13,18,0,5,0,4,0,5,10,15,20,23,10,8,0,5,10,15,20,25,30,35,40].getD p.val 0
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
theorem grid : GridSpan 7 114 122 404 := by
  let roster : (Σ i : Fin 7, Fin (M i)) ≃ Fin 404 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  exact grid_of_canonical_pure_physical_plan101 (a:=7) (b:=114) (c:=122) (r:=404) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms grid
end RectangularH3.EarlyTransport46.SevenPacket106.B114
