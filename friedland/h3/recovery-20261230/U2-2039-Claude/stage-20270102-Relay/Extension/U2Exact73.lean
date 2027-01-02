import U2CentralFinal
namespace RectangularH3.U2Jan.Exact73
open Boundary CentralPlan CentralCycle CentralRounding CentralRate
open LowLayout (rank0 expect spread d_eq)
open Distribution (Reduced localAll)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 49000
variable {a b t z : ℕ}
local notation "R0" => rank0 a b t
local notation "T0" => instanceTable a b t
local notation "m0" => mass a b t
local notation "D0" => 2*m0-b

structure Allowed (a b t z : ℕ) : Prop where
  core : 5≤a ∧ a≤8 ∧ mass a b t+1≤b ∧ b≤2*mass a b t ∧ 2*mass a b t+2≤a+b-2+t
  cap : 3*(2*mass a b t-b+2)+2≤mass a b t
  rules : Shape (instanceTable a b t) a (mass a b t) (2*mass a b t-b) ∧
    Reduced (instanceTable a b t) a (mass a b t) (2*mass a b t-b) z ∧
    CentralDirect.Direct (instanceTable a b t) a z

variable (w : Allowed a b t z)
section
include w
theorem inputs : Shape T0 a m0 D0 ∧ Reduced T0 a m0 D0 z ∧ CentralDirect.Direct T0 a z :=
  w.rules

theorem room (i j : Fin a) : 2*(T0).d i.val + (T0).d j.val ≤ (T0).M i.val := by
  obtain ⟨s,test,_⟩ := inputs w
  have e := test.2.1
  have x := s.source i.val i.isLt
  have y := s.source j.val j.isLt
  omega

theorem split (i : Fin a) :
    let k := i.val
    (T0).M k=p T0 z k+e T0 z k+q T0 z k ∧ r T0 z k<(T0).d k ∧
    ((e T0 z k=0 ∧ r T0 z k=0) ∨ e T0 z k=1) ∧
    (T0).d k+6≤p T0 z k ∧ (T0).d k+6≤q T0 z k := by
  obtain ⟨_,test,_⟩ := inputs w
  obtain ⟨d,c,f⟩ := test.2.2 i.val i.isLt
  obtain ⟨a1,a2,a3⟩ := CentralColumns.split (show 0<(T0).d i.val by omega) c
  obtain ⟨l,_,pq⟩ := f i.val i.isLt
  exact ⟨a1,a2,a3,l.trans (pq _ (.inl rfl)).1,l.trans (pq _ (.inr rfl)).1⟩

def layout : Relay.Plan a where
  lo := w.core.1
  hi := w.core.2.1
  h i := (T0).d i.val
  pad i := (T0).M i.val-2*(T0).d i.val
  v i := r T0 z i.val
  extra i j := if j.val < p T0 z i.val-(T0).d i.val then 0 else
    if j.val+e T0 z i.val < (T0).M i.val-2*(T0).d i.val then 1 else 2
  room i j := by have := room w j i;omega
  via i := by
    have r0 := (split w i).2.1
    have up : (T0).d i.val ≤ (T0).d (Compact.A i).val+1 :=
      spread (by have := w.core.1;omega : 0<a) b R0 _ _
    omega

theorem width (i : Fin a) : (layout w).M i=count59 R0 i := by
  change 2*(T0).d i.val+((T0).M i.val-2*(T0).d i.val) = (T0).M i.val
  have := room w i i
  omega

theorem full_size : Fintype.card (layout w).Point=expected a b (a+b-2+t) := by
  rw [Relay.Plan.size,←expect w.core.1]
  exact (Finset.sum_congr rfl (fun i _ => width w i)).trans (counts59 (by have := w.core.1;omega) _)

theorem wide (i : Fin a) :
    b+(layout w).h i=(layout w).M i+(layout w).M (next59 i) := by
  rw [width,width]
  change b+(T0).d i.val=_
  have pos := ((inputs w).2.1.2.2 i.val i.isLt).1
  change 2 ≤ (instanceTable a b t).d i.val at pos
  change b+(instanceTable a b t).d i.val=_
  rw [d_eq] at pos ⊢
  unfold shared59 at *
  omega

theorem bound (i : Fin a) :
    (layout w).M i≤b ∧ (layout w).M i+(layout w).M (prev59 i)≤a+b-2+t := by
  obtain ⟨_,_,hb,ht,upper⟩ := w.core
  obtain ⟨s,_,_⟩ := inputs w
  have l := (s.source i.val i.isLt).2.1
  have y := (s.source (prev59 i).val (prev59 i).isLt).2.1
  rw [width,width]
  change (T0).M i.val≤b ∧ (T0).M i.val+(T0).M (prev59 i).val≤a+b-2+t
  unfold mass at *
  omega

theorem local73 : LowPair.Local73 T0 a z := by
  obtain ⟨s,test,h⟩ := inputs w
  exact localAll s test h

end
/-- The exact convention in §8.45, also for the no-star case. -/
def cutAt (a b t : ℕ) (z : ℕ) (i : Fin a) :=
  if r (instanceTable a b t) z i.val=0 then (instanceTable a b t).d i.val-1 else r (instanceTable a b t) z i.val

include w in
theorem strict (i : Fin a) : 0<cutAt a b t z i ∧ cutAt a b t z i<(T0).d i.val := by
  have lo := ((inputs w).2.1.2.2 i.val i.isLt).1
  have up := (split w i).2.1
  unfold cutAt
  split <;>omega

def corrected : Relay.Plan a := { layout w with
  v := cutAt a b t z
  via := by
    intro i
    have l := (strict w i).2
    have up : (T0).d i.val ≤ (T0).d (Compact.A i).val+1 :=
      spread (by have := w.core.1;omega : 0<a) b R0 _ _
    change cutAt a b t z i ≤ (T0).d (Compact.A i).val
    omega }

theorem rangeM (i : Fin a) :
    m0≤(corrected w).M i ∧ (corrected w).M i≤m0+1 := by
  change m0≤(layout w).M i ∧ (layout w).M i≤m0+1
  rw [width]
  exact ⟨((inputs w).1.source i.val i.isLt).1,((inputs w).1.source i.val i.isLt).2.1⟩

open Compact Relay.Plan
local notation "U0" => corrected w
theorem pools (i : Fin a) :
    ((U0).pool i 0).card=p T0 z i.val-(T0).d i.val ∧
    ((U0).pool i 1).card=q T0 z i.val-(T0).d i.val ∧
    ((U0).pool i 2).card=e T0 z i.val := by
  let P := p T0 z i.val-(T0).d i.val
  let Q := q T0 z i.val-(T0).d i.val
  let E := e T0 z i.val
  have eq : (U0).pad i=P+Q+E := by
    obtain ⟨s,_,_,l,r⟩ := split w i
    change (T0).M i.val-2*(T0).d i.val=P+Q+E
    unfold P Q E
    omega
  have tag (j : Fin ((U0).pad i)) :
      (U0).extra i j=(if j.val<P then 0 else if j.val+E<(U0).pad i then 1 else 2) := rfl
  refine ⟨(U0).pool_count i 0 0 P (by omega) ?_,(U0).pool_count i 1 P Q (by omega) ?_,
    (U0).pool_count i 2 (P+Q) E (by omega) ?_⟩ <;>
    intro j <;> rw [tag] <;> split_ifs <;> omega

theorem bins (i : Fin a) :
    ((U0).bin i 0).card=p T0 z i.val ∧ ((U0).bin i 1).card=q T0 z i.val ∧
    ((U0).bin i 2).card=e T0 z i.val := by
  obtain ⟨l,r,s⟩ := pools w i
  obtain ⟨_,_,_,d,f⟩ := split w i
  refine ⟨((U0).bin_count i false).trans ?_,((U0).bin_count i true).trans ?_,?_⟩
  · change (T0).d i.val+((U0).pool i 0).card=_
    omega
  · change (T0).d i.val+((U0).pool i 1).card=_
    omega
  rw [(U0).stars i,s]

theorem forwardM (i : Fin a) (j : ℕ) :
    M a R0 (i.val+1+j)=M a R0 ((next59 i).val+j) := by
  unfold next59
  dsimp only
  split
  · rfl
  rw [show i.val+1+j=0+j+a by omega]
  exact (cycle (by omega) _ _).1

theorem index (i : Fin a) :
    (T0).K i.val=b-(U0).M (A i) ∧
    (T0).l i.val=a+b-2+t-((U0).M (A i)+(U0).M (prev59 (A i))) ∧
    (T0).N i.val=Fintype.card (U0).Point-((U0).M (A i)+(U0).M (prev59 (A i))) := by
  have prev : prev59 (A i)=next59 i := (cycle59 (by have := w.core.1;omega) (next59 i)).1
  have one : M a R0 (i.val+1)=(U0).M (next59 i) :=
    (forwardM (b:=b) (t:=t) i 0).trans (width w (next59 i)).symm
  have two : M a R0 (i.val+2)=(U0).M (A i) :=
    (forwardM (b:=b) (t:=t) i 1).trans
      ((forwardM (b:=b) (t:=t) (next59 i) 0).trans (width w (A i)).symm)
  have cnt : Fintype.card (U0).Point=R0 := (full_size w).trans (expect w.core.1).symm
  rw [prev,cnt]
  change b-M a R0 (i.val+2)=_ ∧
    a+b-2+t-(M a R0 (i.val+1)+M a R0 (i.val+2))=_ ∧
    R0-(M a R0 (i.val+1)+M a R0 (i.val+2))=_
  rw [one,two,Nat.add_comm ((U0).M (next59 i))]
  exact ⟨rfl,rfl,rfl⟩

open CentralColumns
theorem tokens (i : Fin a) :
    Nonempty ((U0).Marks i (A i) (askA T0 z i.val)) ∧
    Nonempty ((U0).Marks i (B i) (askB T0 z i.val)) := by
  have lt : (U0).v i<(U0).h i := (strict w i).2
  refine ⟨(U0).marks i false lt ?_,(U0).marks i true lt ?_⟩
  · rw [(bins w i).2.2]
    change askA T0 z i.val=0 ∨ 0<e T0 z i.val ∧
      askA T0 z i.val≤(T0).d i.val-cutAt a b t z i+1
    have := (split w i).2.1
    by_cases r0 : r T0 z i.val=0
    · exact .inl (by simp [askA,e,r0])
    simp [askA,e,r0,cutAt]
    omega
  rw [(bins w i).2.2]
  change askB T0 z i.val=0 ∨ 0<e T0 z i.val ∧ askB T0 z i.val≤cutAt a b t z i+1
  by_cases r0 : r T0 z i.val=0
  · exact .inl (by simp [askB,e,r0])
  simp [askB,e,r0,cutAt]

theorem eligible (x : (U0).Point) : LowPair.Eligible T0 a z ((U0).binSlots x).card := by
  let i := (U0).blk x
  have p0 := (pools w i).1
  have p1 := (pools w i).2.1
  refine ⟨i.val,i.isLt,?_⟩
  unfold binSlots
  split
  · exact ⟨p T0 z i.val,.inl rfl,p0.ge⟩
  next n =>
    rcases (show (U0).tag x=0 ∨ (U0).tag x=1 by omega) with e|e
    · rw [e];exact ⟨p T0 z i.val,.inl rfl,p0.ge⟩
    rw [e];exact ⟨q T0 z i.val,.inr rfl,p1.ge⟩

theorem ordinary (i : Fin a) :
    LowPair.FreeSlots T0 a z i.val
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

theorem full_cuts (g i : Fin a) :
    (corrected w).reducedCuts g i (b-(corrected w).M g) := by
  have cap := w.cap
  have hb := w.core.2.2.2.1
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
  have ok : LowPair.FreeSlots T0 a z i.val c.slots := by rw [hc];exact ordinary w i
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
end RectangularH3.U2Jan.Exact73
