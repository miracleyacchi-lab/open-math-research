import FinitePostDPExecutableArithmetic2039

/-! SOURCE-ONLY bounded witness PROPOSAL. The Python candidate recurrence
    `fb_dp29_candidate.py` supplies the idea; its correctness/completeness
    is NOT an assumption. Every positive is rechecked by dpFastNumeric2039,
    then actual DP29.fast equality and fastGrid in the checked bridge.
    All arithmetic is total Nat; a bad proposal merely misses a cut. -/
namespace RectangularH3.DotFiniteCoverage2039

def dpRankProposal2039 (a b c : Nat) : Nat :=
  (a*b*c+a+b+c-3)/(a+b+c-2)

def dpDegreeProposal2039 (a r i : Nat) : Nat := (i+1)*r/a-i*r/a

def dpPairProposal2039 (a b r i : Nat) : Nat :=
  dpDegreeProposal2039 a r i + dpDegreeProposal2039 a r (i+1)-b

def dpDigitProposal2039 (w i : Nat) : Nat := (w >>> (11*i))%2048

/-- Jump to the first admissible remainder of the current quotient interval,
    or to its next multiple of d. No long inner loop. It is only a proposal;
    the original DP lane checker is still required on the completed word. -/
def dpAdjustProposal2039 (m d z : Nat) : Nat :=
  let s := z%d
  if s=0 then z else z + min (d-s) (2*d-s-(m-(z+d-1)/d))

def dpStepProposal2039 (a b c r k t w : Nat) : Option Nat :=
  let M := dpDegreeProposal2039 a r
  let d := dpPairProposal2039 a b r
  let i := a-1-t%a
  let j := (i+1)%a
  let h := i+k+1
  if 2≤d i ∧ d i<min (b-M (h-1)) (b-M h) then
    let z0 := dpDigitProposal2039 w j + (b-M h)*(c-b-d (h-1))
      -(r-M h-M (h-1))-M j*d j
    let z := dpAdjustProposal2039 (M i) (d i) z0
    if z<2048 ∧ z≤(M i-(b-M (h-1)+3))*d i then
      some (w-(dpDigitProposal2039 w i <<< (11*i))+(z <<< (11*i)))
    else none
  else none

/-- Two reverse cyclic passes as in the archived candidate generator. -/
def dpWordProposal2039 (a b c k : Nat) : Option Nat :=
  let r := dpRankProposal2039 a b c
  Nat.rec (some 0) (fun t old => old.bind (dpStepProposal2039 a b c r k t)) (2*a)

/-- Try only the original legal shifts and recheck every returned word.
    Failure has no mathematical nonhit meaning. -/
def dpFindProposal2039 (a b c : Nat) : List Nat → Option (Nat × Nat)
  | [] => none
  | k::ks =>
    match dpWordProposal2039 a b c k with
    | none => dpFindProposal2039 a b c ks
    | some w => if dpFastNumeric2039 a b c k w then some (k,w)
      else dpFindProposal2039 a b c ks

def dpDeterministicLookup2039 : ExecutableDPWitness2039 := fun x =>
  dpFindProposal2039 x.a x.b (rankHighNumeric2039 x.a x.b x.r) [2,3,4]

end RectangularH3.DotFiniteCoverage2039
