import PackedReduced
import FastRows
namespace RectangularH3.QuotientBinary
open Binary (checkRange)

def checkReducedRow (D : Reduced) (a b c r q : Nat) : Bool :=
  checkRange (fun k => reducedRow D a b c r q k == 2^(q*c+k)) c

theorem assembleReduced {D : Reduced} {a b c e r : Nat}
    (hq : ∀ q, q < e → checkReducedRow D a b c r q = true) :
    checkReduced D a b c e r = true :=
  FastBinary.checkRange_complete hq

theorem reducedRowZero {D : Reduced} {a b c r : Nat} :
    ∀ q, q < 0 → checkReducedRow D a b c r q = true :=
  fun q h => False.elim (Nat.not_lt_zero q h)

theorem reducedRowStep {D : Reduced} {a b c r n : Nat}
    (h : ∀ q, q < n → checkReducedRow D a b c r q = true)
    (hnew : checkReducedRow D a b c r n = true) :
    ∀ q, q < n+1 → checkReducedRow D a b c r q = true := by
  intro q hq
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | rfl
  · exact h q hlt
  · exact hnew

#print axioms assembleReduced
end RectangularH3.QuotientBinary
