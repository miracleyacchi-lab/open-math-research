import PackedGF2Fast

/-! The packed product for one mixed-radix residue class modulo n.
All calculations use pure Nat/Bool, without native decisions or trusted
precomputed identities. The soundness theorem is in OrbitBinary28. -/
namespace RectangularH3.OrbitFixed28

def binaryRow (d : FastBinary.Data) (a b c s n h t : Nat) : Bool :=
  let q := h+n*t
  if q < a*b*c then
    Binary.accum (FastBinary.block d a b c (q%a) ((q/a)%b) (q/a/b)) s == 2^t
  else true

def binaryBucket (d : FastBinary.Data) (a b c s n h : Nat) : Bool :=
  Binary.checkRange (binaryRow d a b c s n h) (a*b*c/n+1)

end RectangularH3.OrbitFixed28
