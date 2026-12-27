import M2EffectiveFloorBudget2135
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
namespace RectangularH3.Gale
open Matrix
abbrev U2SevenOriginalRowsDec27:=Fin 4⊕Fin 3
abbrev U2SeventyFourOriginalSlotsDec27:=(Fin 4×Fin 11)⊕(Fin 3×Fin 10)
def u2trueRowOfSenderFourDec27:Fin 4→Fin 7:=![1,3,5,6]
def u2trueRowOfReceiverThreeDec27:Fin 3→Fin 7:=![0,2,4]
def u2trueNumberOfEarlierReceiverRowsDec27:Fin 4→ℕ:=![1,2,3,3]
def u2trueRowOfSevenDec27:U2SevenOriginalRowsDec27→Fin 7:=Sum.elim u2trueRowOfSenderFourDec27 u2trueRowOfReceiverThreeDec27
def u2trueSlotOfSeventyFourDec27:U2SeventyFourOriginalSlotsDec27→Fin 74
 | .inl (x,i)=>⟨(74*(u2trueRowOfSenderFourDec27 x).val)/7+i.val,by
    fin_cases x <;> simp [u2trueRowOfSenderFourDec27] <;> omega⟩
 | .inr (y,j)=>⟨(74*(u2trueRowOfReceiverThreeDec27 y).val)/7+j.val,by
    fin_cases y <;> simp [u2trueRowOfReceiverThreeDec27] <;> omega⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem u2_the_genuine_four_senders_three_receivers_each_of_their_original_seventyfour_owners_and_their_prefix_budgets_are_exactly_the_original_native_floor_interval_order_dec27 :
 Function.Bijective u2trueRowOfSevenDec27 ∧ Function.Bijective u2trueSlotOfSeventyFourDec27 ∧
 (∀x:Fin 4,∀i:Fin 11,74*(u2trueRowOfSenderFourDec27 x).val/7≤(u2trueSlotOfSeventyFourDec27 (.inl (x,i))).val) ∧
 (∀y:Fin 3,∀j:Fin 10,74*(u2trueRowOfReceiverThreeDec27 y).val/7≤(u2trueSlotOfSeventyFourDec27 (.inr (y,j))).val) ∧
 (∀y:Fin 3,∀x:Fin 4,∀i:Fin 11,(u2trueSlotOfSeventyFourDec27 (.inl (x,i))).val<74*(u2trueRowOfReceiverThreeDec27 y).val/7→u2trueNumberOfEarlierReceiverRowsDec27 x≤y.val) ∧
 (∀i:Fin 4,(i.val+1)*3≤u2trueNumberOfEarlierReceiverRowsDec27 i*4) ∧
 (∀i:Fin 4,u2trueNumberOfEarlierReceiverRowsDec27 i≤3) ∧
 Monotone u2trueNumberOfEarlierReceiverRowsDec27:=by
  decide +kernel
noncomputable section
def u2trueSevenRowsOrderDec27:U2SevenOriginalRowsDec27≃Fin 7:=Equiv.ofBijective u2trueRowOfSevenDec27 u2_the_genuine_four_senders_three_receivers_each_of_their_original_seventyfour_owners_and_their_prefix_budgets_are_exactly_the_original_native_floor_interval_order_dec27.1
def u2trueSeventyFourSlotsOrderDec27:U2SeventyFourOriginalSlotsDec27≃Fin 74:=Equiv.ofBijective u2trueSlotOfSeventyFourDec27 u2_the_genuine_four_senders_three_receivers_each_of_their_original_seventyfour_owners_and_their_prefix_budgets_are_exactly_the_original_native_floor_interval_order_dec27.2.1
def u2TrueSharedRowsFourThreeDec27{T:Type*}[Zero T][One T](g:Fin 3→Fin 4→Fin 11→T):
 U2SevenOriginalRowsDec27→U2SeventyFourOriginalSlotsDec27→T
 | .inl x,.inl (x',_)=>if x'=x then 1 else 0
 | .inl _,.inr _=>0
 | .inr y,.inl (x,i)=>g y x i
 | .inr y,.inr (y',_)=>if y'=y then 1 else 0
theorem u2_the_single_native_mixed_table_with_four_senders_and_three_receivers_is_historically_floor_supported_at_m_zero_seven_rows_and_seventyfour_true_marks_without_requiring_disallowed_gale_corrections_dec27
 {T:Type*}[Zero T][One T](g:Fin 3→Fin 4→Fin 11→T)
 (none:∀y x,u2trueNumberOfEarlierReceiverRowsDec27 x≤y.val→∀i,g y x i=0):
 M2FloorSupport2135 7 0 74 (fun z t=>u2TrueSharedRowsFourThreeDec27 g (u2trueSevenRowsOrderDec27.symm z) (u2trueSeventyFourSlotsOrderDec27.symm t)):=by
 intro r t
 constructor
 · simp
 · intro _ left
   change t.val<74*r.val/7 at left
   obtain ⟨z,rfl⟩:=u2trueSevenRowsOrderDec27.surjective r
   obtain ⟨s,rfl⟩:=u2trueSeventyFourSlotsOrderDec27.surjective t
   rw [u2trueSevenRowsOrderDec27.symm_apply_apply,u2trueSeventyFourSlotsOrderDec27.symm_apply_apply]
   obtain ⟨_,_,first,second,support,_⟩:=u2_the_genuine_four_senders_three_receivers_each_of_their_original_seventyfour_owners_and_their_prefix_budgets_are_exactly_the_original_native_floor_interval_order_dec27
   rcases z with x|y
   · rcases s with ⟨x',i⟩|⟨y',j⟩
     · by_cases same:x'=x
       · subst x';exact (Nat.not_lt_of_le (first x i) left).elim
       · simp [u2TrueSharedRowsFourThreeDec27,same]
     · rfl
   · rcases s with ⟨x,i⟩|⟨y',j⟩
     · exact none _ _ (support _ _ _ left) _
     · by_cases same:y'=y
       · subst y';exact (Nat.not_lt_of_le (second y j) left).elim
       · simp [u2TrueSharedRowsFourThreeDec27,same]
end
end RectangularH3.Gale
