import PackedReduced
import FastRows
namespace RectangularH3.QuotientBinary
open Binary (checkRange)

def checkPartsRow (D : Reduced) (a b r q : Nat) : Bool :=
  checkRange (fun t =>
    checkRange (fun i => pu D.d b q t i == if (D.uc.at (q*r+t)).testBit i then 1 else 0) a &&
    checkRange (fun j => pv D.d a b q t j == if (D.vc.at (q*r+t)).testBit j then 1 else 0) b) r

theorem assembleParts {D : Reduced} {a b e r : Nat}
    (hq : ∀ q, q < e → checkPartsRow D a b r q = true) :
    checkParts D a b e r = true :=
  FastBinary.checkRange_complete hq

theorem partsRowZero {D : Reduced} {a b r : Nat} :
    ∀ q, q < 0 → checkPartsRow D a b r q = true :=
  fun q h => False.elim (Nat.not_lt_zero q h)

theorem partsRowStep {D : Reduced} {a b r n : Nat}
    (h : ∀ q, q < n → checkPartsRow D a b r q = true)
    (hnew : checkPartsRow D a b r n = true) :
    ∀ q, q < n+1 → checkPartsRow D a b r q = true := by
  intro q hq
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | rfl
  · exact h q hlt
  · exact hnew

#print axioms assembleParts
end RectangularH3.QuotientBinary
