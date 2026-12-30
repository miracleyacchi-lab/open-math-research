import FinitePostDPExecutableArithmetic2039

/-! SOURCE-ONLY candidate DP lookup extracted from a bounded contiguous prefix
    of an archived positive TSV. It is NOT a verified hit set or residual
    roster; dpHitNumeric2039 rechecks actual original semantics. -/
namespace RectangularH3.DotFiniteCoverage2039.DotWidth13x212039

def dpLookup2039 : ExecutableDPWitness2039 := fun x =>
  if x.a=13 ∧ x.b=21 then (
    match x.r with
    | 166 => some (2,12980742146337069431614211012710400)
    | 171 => some (4,65334214452624684211144441414553819938822)
    | 172 => some (3,70797350606255420560034628855530973573120)
    | _ => none)
  else none

end RectangularH3.DotFiniteCoverage2039.DotWidth13x212039
