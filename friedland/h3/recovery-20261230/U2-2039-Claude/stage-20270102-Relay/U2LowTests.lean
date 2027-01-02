import U2Arrangement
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

theorem tokens (i : Fin a) :
    Nonempty ((U0).Marks i (A i) (askA T0 z0 i.val)) ∧
    Nonempty ((U0).Marks i (B i) (askB T0 z0 i.val)) := by
  have lt : (U0).v i<(U0).h i := (strict w i).2
  refine ⟨(U0).marks i false lt ?_,(U0).marks i true lt ?_⟩
  · rw [(bins w i).2.2]
    change askA T0 z0 i.val=0 ∨ 0<e T0 z0 i.val ∧
      askA T0 z0 i.val≤(T0).d i.val-cutAt a b t i+1
    have := (split w i).2.1
    by_cases r0 : r T0 z0 i.val=0
    · exact .inl (by simp [askA,e,r0])
    simp [askA,e,r0,cutAt]
    omega
  rw [(bins w i).2.2]
  change askB T0 z0 i.val=0 ∨ 0<e T0 z0 i.val ∧ askB T0 z0 i.val≤cutAt a b t i+1
  by_cases r0 : r T0 z0 i.val=0
  · exact .inl (by simp [askB,e,r0])
  simp [askB,e,r0,cutAt]

theorem eligible (x : (U0).Point) : LowPair.Eligible T0 a z0 ((U0).binSlots x).card := by
  let i := (U0).blk x
  have p0 := (pools w i).1
  have p1 := (pools w i).2.1
  refine ⟨i.val,i.isLt,?_⟩
  unfold binSlots
  split
  · exact ⟨p T0 z0 i.val,.inl rfl,p0.ge⟩
  next n =>
    rcases (show (U0).tag x=0 ∨ (U0).tag x=1 by omega) with e|e
    · rw [e];exact ⟨p T0 z0 i.val,.inl rfl,p0.ge⟩
    rw [e];exact ⟨q T0 z0 i.val,.inr rfl,p1.ge⟩

theorem ordinary (i : Fin a) :
    LowPair.FreeSlots T0 a z0 i.val
      (fun x : ↥((U0).plain i (prev59 i) (A i)) => (U0).binSlots x.val) := by
  refine ⟨?_,fun x => eligible w x.val⟩
  have count := (U0).enough i (prev59 i) (A i)
  rw [←(index w i).2.2,(bins w i).1,(bins w i).2.2,(bins w (prev59 i)).2.1,
    (bins w (prev59 i)).2.2] at count
  refine le_trans ?_ count
  have id : (T0).prev i.val=(prev59 i).val := rfl
  unfold delta
  rw [id]
  exact Nat.sub_le_sub_left (Nat.le_add_right _ _) _

theorem testsAt (i : Fin a) :
    (U0).Local (A i) ((T0).K i.val) ((T0).l i.val-2+2) := by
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
  exact c.local_full X Y extra y R T hx hy allow top

theorem tests : LocalTests w := by
  intro g
  let i := prev59 (prev59 g)
  have ha : 3≤a := by have := w.core.1;omega
  have dest : A i=g := by
    unfold A i
    rw [(cycle59 ha (prev59 g)).2.1,(cycle59 ha g).2.1]
  have at_i := testsAt w i
  rw [Nat.sub_add_cancel (local73 w i.val i.isLt).1,(index w i).1,(index w i).2.1,dest] at at_i
  exact at_i

include w in
theorem grid78 (ha : 7≤a) : Goal a b t := large w ha (tests w)
theorem gridPairs (rev : ∀g,(U0).opposite b g) : Goal a b t := small w rev (tests w)

theorem sample_grid : GridSpan 7 20000 26673 (expected 7 20000 26673) :=
  grid78 sample le_rfl

#print axioms tokens
#print axioms ordinary
#print axioms tests
#print axioms grid78
#print axioms gridPairs
#print axioms sample_grid
end
end RectangularH3.U2Jan.LowLayout
