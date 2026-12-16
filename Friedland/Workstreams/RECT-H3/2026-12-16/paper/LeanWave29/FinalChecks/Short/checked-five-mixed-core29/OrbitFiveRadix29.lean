import OrbitFiveCore28

/-! Purely computational mixed-radix verifier. Rather than scanning all
pairs (j,k) for each bucket, enumerate exactly h, h+n, ... .  As the
addresses are intrinsic there is no user-provided row permutation. -/
namespace RectangularH3.OrbitFixed28.Five.Radix29

def flat : Layout := ⟨0,0,0,0,0⟩

def checkRow (d : Data) (a b c s n h t : Nat) : Bool :=
  let q := h+n*t
  if q < a*b*c then
    decide (t < d.cols) &&
      Lanes.ok (total flat d a b c s (q%a) (q/a%b) (q/a/b) id s) t d.longMask
  else true

def test (d : Data) (a b c s n h : Nat) : Bool :=
  valid d a b c s && Binary.checkRange (checkRow d a b c s n h) (a*b*c/n+1)

end RectangularH3.OrbitFixed28.Five.Radix29
