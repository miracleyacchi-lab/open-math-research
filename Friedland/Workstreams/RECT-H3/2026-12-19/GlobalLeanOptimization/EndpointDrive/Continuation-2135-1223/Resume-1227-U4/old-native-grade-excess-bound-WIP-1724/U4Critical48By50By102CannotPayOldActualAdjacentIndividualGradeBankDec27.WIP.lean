import U4OriginalTwoStockEveryGenuineDistinctGradeBankMustPayTheWholeReceiverExcessAboveOneRoundedBillDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open scoped BigOperators Nat
open U1AllOwner.HeteroWhole.Flow
namespace RectangularH3.Backwards107.YearEnd
set_option maxHeartbeats 1200000

theorem original_individual_native_two_stock_grade_bank_cannot_pay_true_48_50_102_dec27 :
 ¬someOriginalIndividualFlow 48 50 102 1237=true:=by
 intro hit
 unfold someOriginalIndividualFlow at hit
 obtain ⟨x,q⟩:=of_decide_eq_true hit
 unfold finiteNativeFlowTest at q
 obtain ⟨hh,hn,ab,heavy,inside,dis,width,LL,HH⟩:=of_decide_eq_true q
 let I(l:Fin 89)(h:Fin 13):Finset ℕ:=entryItems x l h
 have subj(l h j)(hj:j∈I l h):j≤12:=by
   have y:=Finset.mem_range.mp (inside l h hj)
   have z:((x l h).1.val)<14:=(x l h).1.isLt
   omega
 have disj:∀ h l v,l≠v→Disjoint (I l h) (I v h):=dis
 have light(l:Fin 89):12≤∑ h,∑ j∈I l h,2*j:=by
   have low:=LL l
   change 1368≤1357+(∑ h,∑ j∈I l h,2*j) at low
   have eq : (∑ h,∑ j∈I l h,2*j)=2*(∑ h,∑ j∈I l h,j):=by simp [Finset.mul_sum]
   omega
 have high(h:Fin 13):(∑ l,∑ j∈I l h,2*j)≤84:=by
   have z:=HH h
   change 1295≤1224+(156-(∑ l,∑ j∈I l h,2*j)) at z
   have eq : (∑ l,∑ j∈I l h,2*j)=2*(∑ l,∑ j∈I l h,j):=by simp [Finset.mul_sum]
   omega
 have bound:=true_whole_native_grade_bank_requires_a_high_grade_excess_budget_dec27
  (N:=89)(H:=13)(n:=12)(Q:=12)(U:=84) I subj disj (by decide) light high
 change 1068≤834 at bound
 omega
#check @original_individual_native_two_stock_grade_bank_cannot_pay_true_48_50_102_dec27
#print axioms original_individual_native_two_stock_grade_bank_cannot_pay_true_48_50_102_dec27
end RectangularH3.Backwards107.YearEnd
