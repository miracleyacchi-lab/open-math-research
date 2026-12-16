import PackedQuotient
import FastRows
namespace RectangularH3.QuotientBinary
open Binary (checkRange)

def checkProjRow (d : Data) (a b c r q : Nat) : Bool :=
  checkRange (fun k => projRow d a b c r q k == 2^(q*c+k)) c

theorem assembleProj {d : Data} {a b c e r : Nat}
    (hq : ∀ q, q < e → checkProjRow d a b c r q = true) :
    checkProj d a b c e r = true :=
  FastBinary.checkRange_complete hq

theorem projRowZero {d : Data} {a b c r : Nat} :
    ∀ q, q < 0 → checkProjRow d a b c r q = true :=
  fun q h => False.elim (Nat.not_lt_zero q h)

theorem projRowStep {d : Data} {a b c r n : Nat}
    (h : ∀ q, q < n → checkProjRow d a b c r q = true)
    (hnew : checkProjRow d a b c r n = true) :
    ∀ q, q < n+1 → checkProjRow d a b c r q = true := by
  intro q hq
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | rfl
  · exact h q hlt
  · exact hnew

#print axioms assembleProj
end RectangularH3.QuotientBinary
