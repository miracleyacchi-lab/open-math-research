import ThirdCanonicalActualPacketWidth103
import PrefixPhysical106

namespace RectangularH3.EarlyTransport46.FourPacket106.B17
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 4) : ℕ := [8,10,9,10].getD i.val 0
def d (i : Fin 4) : Fin 2 := Fin.ofNat 2 ([0,1,1,0].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 4) : ℕ := ([[0, 0, 12, 6],[10, 6, 0, 3]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 4 // d i=j}
abbrev ok (i g : Fin 4) := i≠g ∧ finRotate 4 i≠g
abbrev P0 := Fin 7
def sraw0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[0,0,0,3,3,3,3].getD p.val 0)
def target0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[2,3,3,2,2,2,2].getD p.val 0)
def size0 (p : P0) : ℕ := #[2,3,3,2,2,3,3].getD p.val 0
def sstart0 (p : P0) : ℕ := #[0,2,5,0,2,4,7].getD p.val 0
def tstart0 (p : P0) : ℕ := #[0,0,3,2,4,6,9].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 6
def sraw1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[1,1,1,2,2,2].getD p.val 0)
def target1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[0,0,3,0,1,1].getD p.val 0)
def size1 (p : P1) : ℕ := #[3,4,3,3,3,3].getD p.val 0
def sstart1 (p : P1) : ℕ := #[0,3,7,0,3,6].getD p.val 0
def tstart1 (p : P1) : ℕ := #[0,3,0,7,0,3].getD p.val 0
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
theorem grid : GridSpan 4 17 22 37 := by
  let roster : (Σ i : Fin 4, Fin (M i)) ≃ Fin 37 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  refine grid_of_actual_width_canonical_plan103 (a:=4) (b:=17) (c:=22) (r:=37) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro g j p hg
  subst g
  revert p
  refine Fin.cases ?_ ?_ j
  · change ∀ p : P0, size0 p ≤ 22-(M (target0 p)+M ((finRotate 4).symm (target0 p)))
    decide +kernel
  · intro j
    refine Fin.cases ?_ (fun q => q.elim0) j
    change ∀ p : P1, size1 p ≤ 22-(M (target1 p)+M ((finRotate 4).symm (target1 p)))
    decide +kernel
#print axioms grid
end RectangularH3.EarlyTransport46.FourPacket106.B17

namespace RectangularH3.EarlyTransport46.FourPacket106.B18
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 4) : ℕ := [9,10,10,10].getD i.val 0
def d (i : Fin 4) : Fin 2 := Fin.ofNat 2 ([0,1,1,0].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 4) : ℕ := ([[0, 6, 10, 3],[10, 4, 0, 6]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 4 // d i=j}
abbrev ok (i g : Fin 4) := i≠g ∧ finRotate 4 i≠g
abbrev P0 := Fin 7
def sraw0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[0,0,0,3,3,3,3].getD p.val 0)
def target0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[2,2,3,1,1,2,2].getD p.val 0)
def size0 (p : P0) : ℕ := #[3,3,3,3,3,2,2].getD p.val 0
def sstart0 (p : P0) : ℕ := #[0,3,6,0,3,6,8].getD p.val 0
def tstart0 (p : P0) : ℕ := #[0,3,0,0,3,6,8].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 6
def sraw1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[1,1,1,2,2,2].getD p.val 0)
def target1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[0,3,3,0,0,1].getD p.val 0)
def size1 (p : P1) : ℕ := #[4,3,3,3,3,4].getD p.val 0
def sstart1 (p : P1) : ℕ := #[0,4,7,0,3,6].getD p.val 0
def tstart1 (p : P1) : ℕ := #[0,0,3,4,7,0].getD p.val 0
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
theorem grid : GridSpan 4 18 23 39 := by
  let roster : (Σ i : Fin 4, Fin (M i)) ≃ Fin 39 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  refine grid_of_actual_width_canonical_plan103 (a:=4) (b:=18) (c:=23) (r:=39) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro g j p hg
  subst g
  revert p
  refine Fin.cases ?_ ?_ j
  · change ∀ p : P0, size0 p ≤ 23-(M (target0 p)+M ((finRotate 4).symm (target0 p)))
    decide +kernel
  · intro j
    refine Fin.cases ?_ (fun q => q.elim0) j
    change ∀ p : P1, size1 p ≤ 23-(M (target1 p)+M ((finRotate 4).symm (target1 p)))
    decide +kernel
#print axioms grid
end RectangularH3.EarlyTransport46.FourPacket106.B18

namespace RectangularH3.EarlyTransport46.FourPacket106.B19
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 4) : ℕ := [10,10,10,11].getD i.val 0
def d (i : Fin 4) : Fin 2 := Fin.ofNat 2 ([0,0,1,1].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 4) : ℕ := ([[0, 0, 10, 10],[6, 12, 3, 0]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 4 // d i=j}
abbrev ok (i g : Fin 4) := i≠g ∧ finRotate 4 i≠g
abbrev P0 := Fin 8
def sraw0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[0,0,0,0,1,1,1,1].getD p.val 0)
def target0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[2,2,2,2,3,3,3,3].getD p.val 0)
def size0 (p : P0) : ℕ := #[2,2,3,3,2,2,3,3].getD p.val 0
def sstart0 (p : P0) : ℕ := #[0,2,4,7,0,2,4,7].getD p.val 0
def tstart0 (p : P0) : ℕ := #[0,2,4,7,0,2,4,7].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 6
def sraw1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[2,2,2,3,3,3].getD p.val 0)
def target1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[0,0,1,1,1,2].getD p.val 0)
def size1 (p : P1) : ℕ := #[3,3,4,4,4,3].getD p.val 0
def sstart1 (p : P1) : ℕ := #[0,3,6,0,4,8].getD p.val 0
def tstart1 (p : P1) : ℕ := #[0,3,0,4,8,0].getD p.val 0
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
theorem grid : GridSpan 4 19 24 41 := by
  let roster : (Σ i : Fin 4, Fin (M i)) ≃ Fin 41 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  refine grid_of_actual_width_canonical_plan103 (a:=4) (b:=19) (c:=24) (r:=41) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro g j p hg
  subst g
  revert p
  refine Fin.cases ?_ ?_ j
  · change ∀ p : P0, size0 p ≤ 24-(M (target0 p)+M ((finRotate 4).symm (target0 p)))
    decide +kernel
  · intro j
    refine Fin.cases ?_ (fun q => q.elim0) j
    change ∀ p : P1, size1 p ≤ 24-(M (target1 p)+M ((finRotate 4).symm (target1 p)))
    decide +kernel
#print axioms grid
end RectangularH3.EarlyTransport46.FourPacket106.B19

namespace RectangularH3.EarlyTransport46.FourPacket106.B20
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 4) : ℕ := [10,11,11,11].getD i.val 0
def d (i : Fin 4) : Fin 2 := Fin.ofNat 2 ([0,1,1,0].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 4) : ℕ := ([[0, 2, 11, 8],[11, 8, 0, 3]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 4 // d i=j}
abbrev ok (i g : Fin 4) := i≠g ∧ finRotate 4 i≠g
abbrev P0 := Fin 8
def sraw0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[0,0,0,0,3,3,3,3].getD p.val 0)
def target0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[2,3,3,3,1,2,2,2].getD p.val 0)
def size0 (p : P0) : ℕ := #[2,2,3,3,2,3,3,3].getD p.val 0
def sstart0 (p : P0) : ℕ := #[0,2,4,7,0,2,5,8].getD p.val 0
def tstart0 (p : P0) : ℕ := #[0,0,2,5,0,2,5,8].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 6
def sraw1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[1,1,1,2,2,2].getD p.val 0)
def target1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[0,0,3,0,1,1].getD p.val 0)
def size1 (p : P1) : ℕ := #[4,4,3,3,4,4].getD p.val 0
def sstart1 (p : P1) : ℕ := #[0,4,8,0,3,7].getD p.val 0
def tstart1 (p : P1) : ℕ := #[0,4,0,8,0,4].getD p.val 0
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
theorem grid : GridSpan 4 20 25 43 := by
  let roster : (Σ i : Fin 4, Fin (M i)) ≃ Fin 43 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  refine grid_of_actual_width_canonical_plan103 (a:=4) (b:=20) (c:=25) (r:=43) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro g j p hg
  subst g
  revert p
  refine Fin.cases ?_ ?_ j
  · change ∀ p : P0, size0 p ≤ 25-(M (target0 p)+M ((finRotate 4).symm (target0 p)))
    decide +kernel
  · intro j
    refine Fin.cases ?_ (fun q => q.elim0) j
    change ∀ p : P1, size1 p ≤ 25-(M (target1 p)+M ((finRotate 4).symm (target1 p)))
    decide +kernel
#print axioms grid
end RectangularH3.EarlyTransport46.FourPacket106.B20

namespace RectangularH3.EarlyTransport46.FourPacket106.B21
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 4) : ℕ := [11,11,11,12].getD i.val 0
def d (i : Fin 4) : Fin 2 := Fin.ofNat 2 ([0,0,1,1].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 4) : ℕ := ([[8, 0, 2, 12],[3, 12, 8, 0]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 4 // d i=j}
abbrev ok (i g : Fin 4) := i≠g ∧ finRotate 4 i≠g
abbrev P0 := Fin 8
def sraw0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[0,0,0,0,1,1,1,1].getD p.val 0)
def target0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[2,3,3,3,0,0,0,3].getD p.val 0)
def size0 (p : P0) : ℕ := #[2,3,3,3,2,3,3,3].getD p.val 0
def sstart0 (p : P0) : ℕ := #[0,2,5,8,0,2,5,8].getD p.val 0
def tstart0 (p : P0) : ℕ := #[0,0,3,6,0,2,5,9].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 6
def sraw1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[2,2,2,3,3,3].getD p.val 0)
def target1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[0,1,1,1,2,2].getD p.val 0)
def size1 (p : P1) : ℕ := #[3,4,4,4,4,4].getD p.val 0
def sstart1 (p : P1) : ℕ := #[0,3,7,0,4,8].getD p.val 0
def tstart1 (p : P1) : ℕ := #[0,0,4,8,0,4].getD p.val 0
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
theorem grid : GridSpan 4 21 26 45 := by
  let roster : (Σ i : Fin 4, Fin (M i)) ≃ Fin 45 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  refine grid_of_actual_width_canonical_plan103 (a:=4) (b:=21) (c:=26) (r:=45) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro g j p hg
  subst g
  revert p
  refine Fin.cases ?_ ?_ j
  · change ∀ p : P0, size0 p ≤ 26-(M (target0 p)+M ((finRotate 4).symm (target0 p)))
    decide +kernel
  · intro j
    refine Fin.cases ?_ (fun q => q.elim0) j
    change ∀ p : P1, size1 p ≤ 26-(M (target1 p)+M ((finRotate 4).symm (target1 p)))
    decide +kernel
#print axioms grid
end RectangularH3.EarlyTransport46.FourPacket106.B21

namespace RectangularH3.EarlyTransport46.FourPacket106.B22
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 4) : ℕ := [11,12,12,12].getD i.val 0
def d (i : Fin 4) : Fin 2 := Fin.ofNat 2 ([0,1,1,0].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 4) : ℕ := ([[0, 0, 15, 8],[12, 12, 0, 0]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 4 // d i=j}
abbrev ok (i g : Fin 4) := i≠g ∧ finRotate 4 i≠g
abbrev P0 := Fin 8
def sraw0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[0,0,0,0,3,3,3,3].getD p.val 0)
def target0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[2,3,3,3,2,2,2,2].getD p.val 0)
def size0 (p : P0) : ℕ := #[3,2,3,3,3,3,3,3].getD p.val 0
def sstart0 (p : P0) : ℕ := #[0,3,5,8,0,3,6,9].getD p.val 0
def tstart0 (p : P0) : ℕ := #[0,0,2,5,3,6,9,12].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 6
def sraw1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[1,1,1,2,2,2].getD p.val 0)
def target1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[0,0,0,1,1,1].getD p.val 0)
def size1 (p : P1) : ℕ := #[4,4,4,4,4,4].getD p.val 0
def sstart1 (p : P1) : ℕ := #[0,4,8,0,4,8].getD p.val 0
def tstart1 (p : P1) : ℕ := #[0,4,8,0,4,8].getD p.val 0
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
theorem grid : GridSpan 4 22 27 47 := by
  let roster : (Σ i : Fin 4, Fin (M i)) ≃ Fin 47 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  refine grid_of_actual_width_canonical_plan103 (a:=4) (b:=22) (c:=27) (r:=47) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro g j p hg
  subst g
  revert p
  refine Fin.cases ?_ ?_ j
  · change ∀ p : P0, size0 p ≤ 27-(M (target0 p)+M ((finRotate 4).symm (target0 p)))
    decide +kernel
  · intro j
    refine Fin.cases ?_ (fun q => q.elim0) j
    change ∀ p : P1, size1 p ≤ 27-(M (target1 p)+M ((finRotate 4).symm (target1 p)))
    decide +kernel
#print axioms grid
end RectangularH3.EarlyTransport46.FourPacket106.B22

namespace RectangularH3.EarlyTransport46.FourPacket106.B23
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 4) : ℕ := [12,12,12,13].getD i.val 0
def d (i : Fin 4) : Fin 2 := Fin.ofNat 2 ([0,0,1,1].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 4) : ℕ := ([[9, 0, 0, 15],[3, 12, 10, 0]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 4 // d i=j}
abbrev ok (i g : Fin 4) := i≠g ∧ finRotate 4 i≠g
abbrev P0 := Fin 8
def sraw0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[0,0,0,0,1,1,1,1].getD p.val 0)
def target0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[3,3,3,3,0,0,0,3].getD p.val 0)
def size0 (p : P0) : ℕ := #[3,3,3,3,3,3,3,3].getD p.val 0
def sstart0 (p : P0) : ℕ := #[0,3,6,9,0,3,6,9].getD p.val 0
def tstart0 (p : P0) : ℕ := #[0,3,6,9,0,3,6,12].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 8
def sraw1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[2,2,2,2,3,3,3,3].getD p.val 0)
def target1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[0,1,1,1,1,2,2,2].getD p.val 0)
def size1 (p : P1) : ℕ := #[3,3,3,3,3,3,3,4].getD p.val 0
def sstart1 (p : P1) : ℕ := #[0,3,6,9,0,3,6,9].getD p.val 0
def tstart1 (p : P1) : ℕ := #[0,0,3,6,9,0,3,6].getD p.val 0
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
theorem grid : GridSpan 4 23 28 49 := by
  let roster : (Σ i : Fin 4, Fin (M i)) ≃ Fin 49 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  refine grid_of_actual_width_canonical_plan103 (a:=4) (b:=23) (c:=28) (r:=49) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro g j p hg
  subst g
  revert p
  refine Fin.cases ?_ ?_ j
  · change ∀ p : P0, size0 p ≤ 28-(M (target0 p)+M ((finRotate 4).symm (target0 p)))
    decide +kernel
  · intro j
    refine Fin.cases ?_ (fun q => q.elim0) j
    change ∀ p : P1, size1 p ≤ 28-(M (target1 p)+M ((finRotate 4).symm (target1 p)))
    decide +kernel
#print axioms grid
end RectangularH3.EarlyTransport46.FourPacket106.B23

namespace RectangularH3.EarlyTransport46.FourPacket106.B24
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def M (i : Fin 4) : ℕ := [12,13,13,13].getD i.val 0
def d (i : Fin 4) : Fin 2 := Fin.ofNat 2 ([0,1,1,0].getD i.val 0)
def w (j : Fin 2) : ℕ := j.val+1
def Q (j : Fin 2) (g : Fin 4) : ℕ := ([[0, 0, 13, 12],[16, 10, 0, 0]].getD j.val []).getD g.val 0
abbrev Owner (j : Fin 2) := {i : Fin 4 // d i=j}
abbrev ok (i g : Fin 4) := i≠g ∧ finRotate 4 i≠g
abbrev P0 := Fin 9
def sraw0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[0,0,0,0,3,3,3,3,3].getD p.val 0)
def target0 (p : P0) : Fin 4 := Fin.ofNat 4 (#[3,3,3,3,2,2,2,2,2].getD p.val 0)
def size0 (p : P0) : ℕ := #[3,3,3,3,2,2,3,3,3].getD p.val 0
def sstart0 (p : P0) : ℕ := #[0,3,6,9,0,2,4,7,10].getD p.val 0
def tstart0 (p : P0) : ℕ := #[0,3,6,9,0,2,4,7,10].getD p.val 0
theorem class0 : ∀ p : P0,d (sraw0 p)=0 := by decide +kernel
def source0 (p : P0) : Owner 0 := ⟨sraw0 p,class0 p⟩
noncomputable def plan0 : PhysicalPacketPlan96 (fun i : Owner 0 => M i.val) (Q 0) (w 0+1) (fun i g => ok i.val g) :=
  physicalPlanOfPrefix106 _ _ _ _ size0 source0 target0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
abbrev P1 := Fin 8
def sraw1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[1,1,1,1,2,2,2,2].getD p.val 0)
def target1 (p : P1) : Fin 4 := Fin.ofNat 4 (#[0,0,0,0,0,1,1,1].getD p.val 0)
def size1 (p : P1) : ℕ := #[3,3,3,4,3,3,3,4].getD p.val 0
def sstart1 (p : P1) : ℕ := #[0,3,6,9,0,3,6,9].getD p.val 0
def tstart1 (p : P1) : ℕ := #[0,3,6,9,13,0,3,6].getD p.val 0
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
theorem grid : GridSpan 4 24 29 51 := by
  let roster : (Σ i : Fin 4, Fin (M i)) ≃ Fin 51 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  refine grid_of_actual_width_canonical_plan103 (a:=4) (b:=24) (c:=29) (r:=51) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro g j p hg
  subst g
  revert p
  refine Fin.cases ?_ ?_ j
  · change ∀ p : P0, size0 p ≤ 29-(M (target0 p)+M ((finRotate 4).symm (target0 p)))
    decide +kernel
  · intro j
    refine Fin.cases ?_ (fun q => q.elim0) j
    change ∀ p : P1, size1 p ≤ 29-(M (target1 p)+M ((finRotate 4).symm (target1 p)))
    decide +kernel
#print axioms grid
end RectangularH3.EarlyTransport46.FourPacket106.B24
