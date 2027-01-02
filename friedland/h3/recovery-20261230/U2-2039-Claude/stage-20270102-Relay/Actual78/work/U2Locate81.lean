import U2Serial81
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 4500000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Flex81
open Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


theorem locate (u:Idx T a ↪ Fin n) (slots:SlotsOf T a n u)
    (E:ChartPair T b c n z i)
    (pr:Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) E)
    (v:Fin (flexible T a z i.val)) :
    ∃ x:Idx T a,E.right.keep (.inr (.inr (.inr (.inr v))))=u x ∧
      x.1≠killedGroup i ∧ p T z x.1.val≤x.2.val := by
  obtain ⟨w,o,ho,rfl⟩:=pr
  obtain ⟨d,k,h,ne,far⟩:=free_position i w o ho v
  have ha:=w.ha
  let j:Fin a:=⟨(i.val+d.val)%a,Nat.mod_lt _ (by omega)⟩
  have eq:T.M j.val=M a n (i.val+d.val):=by
    rw [w.mass]
    exact periodic (by omega) _ _
  let t:Fin (T.M j.val):=⟨k.val,by rw [eq];exact k.isLt⟩
  refine ⟨⟨j,t⟩,?_,?_,far⟩
  · apply Fin.ext
    change (o (.inr v)).val=(u ⟨j,t⟩).val
    rw [h,slots]
    simp only [addr,Nat.zero_add,Nat.mod_eq_of_lt j.isLt]
    rfl
  change j≠killedGroup i
  intro e
  have ep:(i.val+d.val)%a=(i.val+2)%a:=congrArg Fin.val e
  have left:i.val+d.val<2*a:=by omega
  have right:i.val+2<2*a:=by omega
  have mod_eq (q:ℕ) (lt:q<2*a):q%a=if q<a then q else q-a:=by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [mod_eq _ left,mod_eq _ right] at ep
  split_ifs at ep <;> omega

#print axioms locate

end Flex81
end
end RectangularH3.U2Jan.High77

