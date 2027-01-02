import PlusFocus
import Literal4125
namespace RectangularH3.U2Jan.Literal4125
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option Elab.async false
variable {a b r:ℕ}

theorem row_valid (h:(a,b,r)∈allCases) :
    literalFiniteWindow0031 a b r ∧ ¬Half a b r ∧
    expected a b (smallRankHigh0225 a b r)=r ∧
    GridSpan a b (smallRankHigh0225 a b r) r := by
  have hw:=List.all_eq_true.mp cert_allCases.validRows _ h
  unfold window at hw
  dsimp only at hw
  obtain ⟨w,x,y⟩:=of_decide_eq_true hw
  exact ⟨w,fun p=>p.elim x y,HalfBox.top w,
    PlusBoxes.yes w (List.all_eq_true.mp cert_allCases.eligibleRows _ h)⟩

theorem all4125 : allCases.toFinset.card=4125 ∧
    ∀ a b r, (a,b,r)∈allCases →
      literalFiniteWindow0031 a b r ∧ ¬Half a b r ∧
      expected a b (smallRankHigh0225 a b r)=r ∧ GridSpan a b (smallRankHigh0225 a b r) r :=
  ⟨(List.toFinset_card_of_nodup cert_allCases.nodup).trans cert_allCases.size,
    fun _ _ _ h=>row_valid h⟩

theorem redundant (S:Scope) (h:(a,b,r)∈allCases) :
    ¬PlusBoxes.rest S a b r := by
  intro g
  have v:PlusBoxes.hits a b r=true := List.all_eq_true.mp cert_allCases.eligibleRows _ h
  exact Bool.noConfusion (v.symm.trans g.2)

#print axioms row_valid
#print axioms all4125
#print axioms redundant
#print axioms Original.scope_exact
#print axioms High77.realized
#print axioms PlusPell.strictly_more
#print axioms MultiFinite157.count
#print axioms PublishedSplit.Plus.remaining_three
end RectangularH3.U2Jan.Literal4125
