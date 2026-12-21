import PackedQuotient
namespace RectangularH3.QuotientBinary
open Binary (accum checkRange checked coeff)
open FastBinary (Tree)
structure Reduced where
  d : Data
  uc : Tree
  vc : Tree

/-- The first-two-axis projection is computed separately from z, once for
each quotient row and label. -/
def pu (d : Data) (b q t i : Nat) : Nat :=
  accum (fun j => if (d.proj.at q).testBit (i*b+j) && coeff d.y b t j then 1 else 0) b

def pv (d : Data) (a b q t j : Nat) : Nat :=
  accum (fun i => if (d.proj.at q).testBit (i*b+j) && coeff d.x a t i then 1 else 0) a

def checkParts (D : Reduced) (a b e r : Nat) : Bool :=
  checkRange (fun q => checkRange (fun t =>
      checkRange (fun i => pu D.d b q t i == if (D.uc.at (q*r+t)).testBit i then 1 else 0) a &&
      checkRange (fun j => pv D.d a b q t j == if (D.vc.at (q*r+t)).testBit j then 1 else 0) b) r) e

def reducedRow (D : Reduced) (a b c r q k : Nat) : Nat :=
  accum (fun t => if coeff D.d.z c t k then
    (accum (fun i => if (D.uc.at (q*r+t)).testBit i then D.d.u.at (t*a+i) else 0) a) ^^^
    (accum (fun j => if (D.vc.at (q*r+t)).testBit j then D.d.v.at (t*b+j) else 0) b)
    else 0) r

def checkReduced (D : Reduced) (a b c e r : Nat) : Bool :=
  checkRange (fun q => checkRange (fun k => reducedRow D a b c r q k == 2^(q*c+k)) c) e

theorem checkedU {D : Reduced} {a b e r : Nat} (h : checkParts D a b e r = true)
    (q : Fin e) (t : Fin r) (i : Fin a) :
    pu D.d b q t i = if (D.uc.at (q.val*r+t.val)).testBit i then 1 else 0 := by
  have h₁ := checked (checked h q q.isLt) t t.isLt
  rw [Bool.and_eq_true] at h₁
  exact eq_of_beq (checked h₁.1 i i.isLt)

theorem checkedV {D : Reduced} {a b e r : Nat} (h : checkParts D a b e r = true)
    (q : Fin e) (t : Fin r) (j : Fin b) :
    pv D.d a b q t j = if (D.vc.at (q.val*r+t.val)).testBit j then 1 else 0 := by
  have h₁ := checked (checked h q q.isLt) t t.isLt
  rw [Bool.and_eq_true] at h₁
  exact eq_of_beq (checked h₁.2 j j.isLt)

theorem checkedReduced {D : Reduced} {a b c e r : Nat} (h : checkReduced D a b c e r = true)
    (q : Fin e) (k : Fin c) :
    reducedRow D a b c r q k = 2^(q.val*c+k.val) :=
  eq_of_beq (checked (checked h q q.isLt) k k.isLt)

end RectangularH3.QuotientBinary

