import U2Phase
/- Parametric version of the layout proofs. The linear algebra is shared.
   mkshift.py keeps the index conventions identical to those in LowLayout. -/
namespace RectangularH3.U2Jan.Shifted
open Boundary CentralPlan CentralCycle CentralRounding CentralRate
open LowLayout (rank0 shift expect spread d_eq)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 49000
variable {a b t δ : ℕ}
local notation "R0" => rank0 a b t
local notation "T0" => instanceTable a b t
local notation "z0" => (shift a b t + δ)
local notation "m0" => mass a b t
local notation "D0" => 2*m0-b

structure Allowed (a b t δ : ℕ) : Prop extends LowLayout.Active a b t where
  cap : δ ≤ 2*mass a b t-b+2

variable (w : Allowed a b t δ)
section
include w
theorem inputs : Shape T0 a m0 D0 ∧ Checks73 T0 a m0 D0 z0 ∧ CentralDirect.Direct T0 a z0 := by
  obtain ⟨lo,hi,hb,ht,hu,act,out⟩ := w.core
  exact CentralDirect.actualShift w.cap lo hi hb ht hu act w.frac out

theorem room (i j : Fin a) : 2*(T0).d i.val + (T0).d j.val ≤ (T0).M i.val := by
  obtain ⟨s,test,_⟩ := inputs w
  have e := test.2.1
  have x := s.source i.val i.isLt
  have y := s.source j.val j.isLt
  omega

theorem split (i : Fin a) :
    let k := i.val
    (T0).M k=p T0 z0 k+e T0 z0 k+q T0 z0 k ∧ r T0 z0 k<(T0).d k ∧
    ((e T0 z0 k=0 ∧ r T0 z0 k=0) ∨ e T0 z0 k=1) ∧
    (T0).d k+6≤p T0 z0 k ∧ (T0).d k+6≤q T0 z0 k := by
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
  v i := r T0 z0 i.val
  extra i j := if j.val < p T0 z0 i.val-(T0).d i.val then 0 else
    if j.val+e T0 z0 i.val < (T0).M i.val-2*(T0).d i.val then 1 else 2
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
  rw [d_eq] at pos ⊢
  unfold shared59 at *
  omega

theorem bound (i : Fin a) :
    (layout w).M i≤b ∧ (layout w).M i+(layout w).M (prev59 i)≤a+b-2+t := by
  obtain ⟨lo,hi,hb,ht,upper,_⟩ := w.core
  obtain ⟨s,_,_⟩ := inputs w
  have l := (s.source i.val i.isLt).2.1
  have y := (s.source (prev59 i).val (prev59 i).isLt).2.1
  have d := (removeFloors lo hb (by omega : a+b-2+2=a+b) hi ht (by omega) rfl
    (show m0=_ from rfl)).2.2.2
  rw [width,width]
  change (T0).M i.val≤b ∧ (T0).M i.val+(T0).M (prev59 i).val≤a+b-2+t
  omega

theorem local73 : LowPair.Local73 T0 a z0 := by
  obtain ⟨s,test,h⟩ := inputs w
  exact LowPair.all73 s test h

end
/-- The exact convention in §8.45, also for the no-star case. -/
def cutAt (a b t δ : ℕ) (i : Fin a) :=
  if r (instanceTable a b t) (shift a b t + δ) i.val=0 then ((instanceTable a b t)).d i.val-1 else r (instanceTable a b t) (shift a b t + δ) i.val

include w in
theorem strict (i : Fin a) : 0<cutAt a b t δ i ∧ cutAt a b t δ i<(T0).d i.val := by
  have lo := ((inputs w).2.1.2.2 i.val i.isLt).1
  have up := (split w i).2.1
  unfold cutAt
  split <;>omega

def corrected : Relay.Plan a := { layout w with
  v := cutAt a b t δ
  via := by
    intro i
    have l := (strict w i).2
    have up : (T0).d i.val ≤ (T0).d (Compact.A i).val+1 :=
      spread (by have := w.core.1;omega : 0<a) b R0 _ _
    change cutAt a b t δ i ≤ (T0).d (Compact.A i).val
    omega }

theorem rangeM (i : Fin a) :
    m0≤(corrected w).M i ∧ (corrected w).M i≤m0+1 := by
  change m0≤(layout w).M i ∧ (layout w).M i≤m0+1
  rw [width]
  exact ⟨((inputs w).1.source i.val i.isLt).1,((inputs w).1.source i.val i.isLt).2.1⟩

theorem projection (g : Fin a) (rev : (corrected w).opposite b g) :
    (corrected w).Anchor g (b-(corrected w).M g) := by
  obtain ⟨lo,hi,hb,ht,_⟩ := w.core
  obtain ⟨lm,cap,_⟩ := smallSide lo hi hb ht w.frac
  have low := (rangeM w g).1
  apply (corrected w).anchor (m:=m0) (d:=D0+2) g rev (strict w) (wide w) _
    (bound w g).1 (fun j => ((inputs w).1.source j.val j.isLt).2.2.2) (fun j => (rangeM w j).1)
  · omega
  · have := (inputs w).2.1.1;omega
  intro p q
  exact (rangeM w p).2.trans (Nat.add_le_add_right (rangeM w q).1 _)

theorem projections (ha : 7≤a) (g : Fin a) :
    (corrected w).Anchor g (b-(corrected w).M g) :=
  projection w g fun j hit rev => (Relay.Plan.no_reverse ha w.core.2.1 g j hit rev).elim

def LocalTests : Prop := ∀i,(corrected w).Local i (b-(corrected w).M i)
    (a+b-2+t-((corrected w).M i+(corrected w).M (prev59 i)))

theorem finish (geom : ∀g,(corrected w).Anchor g (b-(corrected w).M g))
    (test : LocalTests w) : Goal a b t :=
  (corrected w).separated (full_size w) (fun j => (wide w j).le) (bound w) geom test

theorem large (ha : 7≤a) (test : LocalTests w) : Goal a b t :=
  finish w (projections w ha) test

theorem small (rev : ∀g,(corrected w).opposite b g) (test : LocalTests w) : Goal a b t :=
  finish w (fun g => projection w g (rev g)) test

open Compact Relay.Plan
local notation "U0" => corrected w
theorem pools (i : Fin a) :
    ((U0).pool i 0).card=p T0 z0 i.val-(T0).d i.val ∧
    ((U0).pool i 1).card=q T0 z0 i.val-(T0).d i.val ∧
    ((U0).pool i 2).card=e T0 z0 i.val := by
  let P := p T0 z0 i.val-(T0).d i.val
  let Q := q T0 z0 i.val-(T0).d i.val
  let E := e T0 z0 i.val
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
    ((U0).bin i 0).card=p T0 z0 i.val ∧ ((U0).bin i 1).card=q T0 z0 i.val ∧
    ((U0).bin i 2).card=e T0 z0 i.val := by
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
    Nonempty ((U0).Marks i (A i) (askA T0 z0 i.val)) ∧
    Nonempty ((U0).Marks i (B i) (askB T0 z0 i.val)) := by
  have lt : (U0).v i<(U0).h i := (strict w i).2
  refine ⟨(U0).marks i false lt ?_,(U0).marks i true lt ?_⟩
  · rw [(bins w i).2.2]
    change askA T0 z0 i.val=0 ∨ 0<e T0 z0 i.val ∧
      askA T0 z0 i.val≤(T0).d i.val-cutAt a b t δ i+1
    have := (split w i).2.1
    by_cases r0 : r T0 z0 i.val=0
    · exact .inl (by simp [askA,e,r0])
    simp [askA,e,r0,cutAt]
    omega
  rw [(bins w i).2.2]
  change askB T0 z0 i.val=0 ∨ 0<e T0 z0 i.val ∧ askB T0 z0 i.val≤cutAt a b t δ i+1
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


def number (a b t δ : ℕ) (i j : Fin a) : ℕ :=
  if j=A i then cutAt a b t δ i else (instanceTable a b t).d i.val-cutAt a b t δ i

/-- At most 64 pairs of group indices, with no point or matrix enumeration. -/
def PairOK (a b t δ : ℕ) : Prop :=
  ∀ i j : Fin a, arc i j → arc j i →
    b+number a b t δ i j+number a b t δ j i ≤
        count59 (rank0 a b t) i+count59 (rank0 a b t) j

instance (a b t δ : ℕ) : Decidable (PairOK a b t δ) := by unfold PairOK;infer_instance

theorem pair_grid (w : Allowed a b t δ) (test : PairOK a b t δ) : Goal a b t := by
  apply gridPairs w
  apply (corrected w).by_flux
  intro i j ij ji
  have r := test i j ij ji
  rw [←width w i,←width w j] at r
  exact r


#print axioms inputs
#print axioms tests
#print axioms pair_grid
end
end RectangularH3.U2Jan.Shifted
