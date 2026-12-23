import Init

/-! The arithmetic checker alone, separated from its verified geometric
consumer. No source tag is changed, no fallback tag or oracle is added.
The equality to BoxATags1225 is verified in BoxANumericBridge1302. -/
namespace RectangularH3.Backwards107

def boxANumLo1302 (a b r : Nat) : Nat :=
  max (b+1) ((r-1)*(a+b-2)/(a*b-r+1)+1)

def boxANumHi1302 (a b r : Nat) : Nat :=
  min ((a-1)*(b-1)-1) (r*(a+b-2)/(a*b-r))

def boxANumEligible1302 (a b r : Nat) : Bool :=
  decide (0<r ∧ r<a*b ∧ r≤1343 ∧ boxANumLo1302 a b r≤boxANumHi1302 a b r ∧
    a+b-2+5≤boxANumHi1302 a b r ∧ 3*b<a*b-r)

def boxANumPremise1302 (a b r tag : Nat) : Bool :=
  decide ((tag=1 ∧ ((2*r)%a=0 ∨ (2*r)%b=0)) ∨
    (tag=2 ∧ 4*(a*b-r-(a+b-2))≤5*(a+b-2)) ∨
    (tag=3 ∧ 2*(a+b-2)≤boxANumHi1302 a b r+5) ∨
    (4≤tag ∧ tag≤9))

def boxANumWidth1302 (a b code : Nat) : Bool :=
  (List.range (min 1344 (a*b))).all fun r =>
    !boxANumEligible1302 a b r ||
      boxANumPremise1302 a b r ((code >>> (4*r))%16)

#print axioms boxANumWidth1302
end RectangularH3.Backwards107
