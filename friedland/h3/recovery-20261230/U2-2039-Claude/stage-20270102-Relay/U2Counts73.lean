import U2MakeSide
namespace RectangularH3.U2Jan.LowLayout
open Boundary CentralPlan CentralCycle CentralRounding CentralRate Compact Relay.Plan
noncomputable section
set_option maxHeartbeats 11000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {a b t : ℕ} (w : Active a b t)
local notation "R0" => rank0 a b t
local notation "T0" => instanceTable a b t
local notation "z0" => shift a b t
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

#print axioms pools
#print axioms bins
#print axioms index
end
end RectangularH3.U2Jan.LowLayout
