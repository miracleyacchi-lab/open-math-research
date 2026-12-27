import U2TheActualOriginalSparse696MarkTableAllSevenOriginalGaleRowsAndTheThreeTrueRemainingReceiverLinesInTheFixedField1009Dec27ExactFinCastR2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open scoped BigOperators
abbrev Native696Slots:=(Fin 3×Fin 10)⊕((Fin 3×Fin 11)⊕Fin 11)
def literal696slot : Native696Slots→Fin 74
 | .inl (y,i)=>⟨21*y.val+i.val,by omega⟩
 | .inr (.inl (y,i))=>⟨21*y.val+10+i.val,by omega⟩
 | .inr (.inr i)=>⟨63+i.val,by omega⟩
def rr696(y:Fin 3):Fin 7:=⟨2*y.val,by omega⟩
def sr696(y:Fin 3):Fin 7:=⟨2*y.val+1,by omega⟩
def genuineMatchedChoice696(y:Fin 3)(i:Fin 11):K:=coefficient (rr696 y) (literal696slot (.inr (.inl (y,i))))
def originalReceiverCoefficient696(y:Fin 3):Native696Slots→K
 | .inl (j,_)=>if j=y then 1 else 0
 | .inr (.inl (j,i))=>if j=y then genuineMatchedChoice696 y i else 0
 | .inr (.inr i)=>if i=0 then 1 else 0
def originalPrivateCoefficient696(y:Fin 3):Native696Slots→K
 | .inr (.inl (j,_))=>if j=y then 1 else 0
 | _=>0
def originalPrivateLast696:Native696Slots→K
 | .inr (.inr _)=>1
 | _=>0
theorem each_actual_entry_of_the_integral_seven_by_74_floor_matrix_has_its_genuine_private_group_matched_sender_or_single_original_last_slot_value_dec27:
 Function.Bijective literal696slot ∧
 (∀y:Fin 3,∀s:Native696Slots,coefficient (rr696 y) (literal696slot s)=originalReceiverCoefficient696 y s) ∧
 (∀y:Fin 3,∀s:Native696Slots,coefficient (sr696 y) (literal696slot s)=originalPrivateCoefficient696 y s) ∧
 (∀s:Native696Slots,coefficient 6 (literal696slot s)=originalPrivateLast696 s):=by decide +kernel
noncomputable def literal696order:Native696Slots≃Fin 74:=Equiv.ofBijective literal696slot each_actual_entry_of_the_integral_seven_by_74_floor_matrix_has_its_genuine_private_group_matched_sender_or_single_original_last_slot_value_dec27.1
private theorem native_one_group_sum696 {X:Type*}[Fintype X][DecidableEq X]{I:Type*}[Fintype I]
 (x:X)(f:X→I→K):(∑y:X,∑i:I,if y=x then f y i else 0)=∑i:I,f x i:=by
 classical
 calc
  _=(∑y:X,if y=x then ∑i:I,f y i else 0):=by
    apply Finset.sum_congr rfl
    intro y _
    by_cases h:y=x <;>simp [h]
  _=_:=by simp

/-- Therefore any original Gale row relation, evaluated at *any* one
physical coordinate, is already the exact four private and three combined
receiver relations. The same last input u(63) is used in all three. -/
theorem the_true_seven_floor_rows_on_the_same_74_owners_are_exactly_the_three_matched_private_sums_and_one_last_private_sum_and_three_native_mixed_relations_dec27
 (u:Fin 74→K)(input:∀z:Fin 7,∑t:Fin 74,coefficient z t*u t=0):
 (∀y:Fin 3,∑i:Fin 11,u (literal696slot (.inr (.inl (y,i))))=0) ∧
 ((∑i:Fin 11,u (literal696slot (.inr (.inr i))))=0) ∧
 (∀y:Fin 3,(∑i:Fin 10,u (literal696slot (.inl (y,i))))+
    (∑i:Fin 11,genuineMatchedChoice696 y i*u (literal696slot (.inr (.inl (y,i)))))+
    u (literal696slot (.inr (.inr 0)))=0):=by
 classical
 obtain ⟨_,r,s,l⟩:=each_actual_entry_of_the_integral_seven_by_74_floor_matrix_has_its_genuine_private_group_matched_sender_or_single_original_last_slot_value_dec27
 have all(z:Fin 7):(∑q:Native696Slots,coefficient z (literal696slot q)*u (literal696slot q))=0:= (literal696order.sum_comp (fun t=>coefficient z t*u t)).trans (input z)
 refine ⟨?_,?_,?_⟩
 · intro y
   simpa [s,Fintype.sum_sum_type,Fintype.sum_prod_type,originalPrivateCoefficient696,ite_mul,native_one_group_sum696] using all (sr696 y)
 · simpa [l,Fintype.sum_sum_type,Fintype.sum_prod_type,originalPrivateLast696] using all 6
 · intro y
   have group:=all (rr696 y)
   simpa [r,Fintype.sum_sum_type,Fintype.sum_prod_type,originalReceiverCoefficient696,ite_mul,native_one_group_sum696,add_assoc] using group
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
