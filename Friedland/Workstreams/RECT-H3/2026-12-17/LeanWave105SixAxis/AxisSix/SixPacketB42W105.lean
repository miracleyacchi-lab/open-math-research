import EarlyCanonicalPurePhysical101
import ThirdPhysicalTable105
namespace RectangularH3.EarlyTransport46.SixPacket105.B42
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 6) : ℕ := [21,22,22,21,22,22].getD i.val 0
def d (i : Fin 6) : Fin 2 := Fin.ofNat 2 ([0,1,0,0,1,0].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 6) : ℕ := ([[0, 11, 6, 21, 33, 15],[20, 11, 4, 9, 0, 0]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 6 // d i=j}
abbrev ok (i g : Fin 6) := i≠g ∧ finRotate 6 i≠g
abbrev P0 := Fin 30
def sraw0 (p : P0) : Fin 6 := Fin.ofNat 6 ([0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,5,5,5,5,5,5,5,5].getD p.val 0)
def target0 (p : P0) : Fin 6 := Fin.ofNat 6 ([2,3,3,3,3,3,3,4,4,4,4,4,4,4,4,1,1,5,5,5,5,5,1,1,2,3,4,4,4,4].getD p.val 0)
def size0 (p : P0) : ℕ := [3,3,3,3,3,3,3,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,2,3,3,3].getD p.val 0
def sstart0 (p : P0) : ℕ := [0,3,6,9,12,15,18,0,2,4,7,10,13,16,19,0,3,6,9,12,15,18,0,2,5,8,11,13,16,19].getD p.val 0
def tstart0 (p : P0) : ℕ := [0,0,3,6,9,12,15,0,2,4,7,10,13,16,19,0,3,0,3,6,9,12,6,8,3,18,22,24,27,30].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfTable105 _ _ _ _ size0 sstart0 tstart0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 11
def sraw1 (p : P1) : Fin 6 := Fin.ofNat 6 ([1,1,1,1,1,4,4,4,4,4,4].getD p.val 0)
def target1 (p : P1) : Fin 6 := Fin.ofNat 6 ([0,0,0,0,3,0,1,1,1,2,3].getD p.val 0)
def size1 (p : P1) : ℕ := [4,4,4,5,5,3,3,4,4,4,4].getD p.val 0
def sstart1 (p : P1) : ℕ := [0,4,8,12,17,0,3,6,10,14,18].getD p.val 0
def tstart1 (p : P1) : ℕ := [0,4,8,12,0,17,0,3,7,0,5].getD p.val 0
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
theorem grid : GridSpan 6 42 49 130 := by
  let roster : (Σ i : Fin 6, Fin (M i)) ≃ Fin 130 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  exact grid_of_canonical_pure_physical_plan101 (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms grid
end RectangularH3.EarlyTransport46.SixPacket105.B42
