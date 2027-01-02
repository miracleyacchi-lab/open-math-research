import U2LiftJoint
import U2PayAmple
import U2LowTests
namespace RectangularH3.U2Jan.LowLayout
open Boundary CentralPlan CentralCycle CentralRounding CentralRate CentralColumns Compact Relay.Plan
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 46000
set_option Elab.async false
variable {a b t : ℕ} (w : Active a b t)
local notation "R0" => rank0 a b t
local notation "T0" => instanceTable a b t
local notation "z0" => shift a b t
local notation "U0" => corrected w

local notation "m0" => mass a b t
local notation "D0" => 2*m0-b

theorem full_cuts (g i : Fin a) :
    (corrected w).reducedCuts g i (b-(corrected w).M g) := by
  obtain ⟨lo,hi,hb,ht,_⟩ := w.core
  obtain ⟨lm,cap,_⟩ := smallSide lo hi hb ht w.frac
  have low := (rangeM w g).1
  apply (corrected w).all_cuts (m:=m0) (d:=D0+2) g i (strict w) (wide w) _
    (bound w g).1 (fun j => ((inputs w).1.source j.val j.isLt).2.2.2) (fun j => (rangeM w j).1)
  · omega
  · have := (inputs w).2.1.1;omega
  intro p q
  exact (rangeM w p).2.trans (Nat.add_le_add_right (rangeM w q).1 _)

theorem start_full (g : Fin a) : (U0).JointStart g (b-(U0).M g) :=
  (U0).start_main g (full_cuts w g)

theorem sharedAt (i : Fin a) :
    (U0).SharedLocal (A i) ((T0).K i.val) ((T0).l i.val-2+2) := by
  have ha : 3≤a := by have := w.core.1;omega
  have ne := Ne.symm (cycle59 ha i).2.2.1
  have eq : B (prev59 i)=A i := by unfold B A;rw [(cycle59 ha i).2.1]
  obtain ⟨ma⟩ := (tokens w i).1
  obtain ⟨mb⟩ := (tokens w (prev59 i)).2
  rw [eq] at mb
  obtain ⟨c,hc⟩ := (U0).arrange i (prev59 i) (A i) ne rfl eq
      (bins w i).1 (bins w (prev59 i)).2.1 ma mb
  have ok : LowPair.FreeSlots T0 a z0 i.val c.slots := by rw [hc];exact ordinary w i
  obtain ⟨X,Y,extra,y,R,T,hx,hy,allow,top⟩ := (local73 w i.val i.isLt).2 c.slots ok
  exact c.shared_full X Y extra y R T hx hy allow top

theorem sharedTests : ∀i,(U0).SharedLocal i (b-(U0).M i)
    (a+b-2+t-((U0).M i+(U0).M (prev59 i))) := by
  intro g
  let i := prev59 (prev59 g)
  have ha : 3≤a := by have := w.core.1;omega
  have dest : A i=g := by
    unfold A i
    rw [(cycle59 ha (prev59 g)).2.1,(cycle59 ha g).2.1]
  have at_i := sharedAt w i
  rw [Nat.sub_add_cancel (local73 w i.val i.isLt).1,(index w i).1,(index w i).2.1,dest] at at_i
  exact at_i

include w in
theorem grid_all : Goal a b t :=
  (U0).from_joint (full_size w) (full_cuts w) (bound w)
    (fun i => (U0).joint_chart i (start_full w i) (sharedTests w i))

#print axioms full_cuts
#print axioms start_full
#print axioms sharedTests
#print axioms grid_all
end
end RectangularH3.U2Jan.LowLayout
