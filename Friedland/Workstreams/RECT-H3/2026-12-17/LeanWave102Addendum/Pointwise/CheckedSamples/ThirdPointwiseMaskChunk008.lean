import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch008 : List Cert := [⟨13,207,3991⟩,
  ⟨13,209,751⟩,
  ⟨13,211,4432⟩,
  ⟨13,213,3550⟩,
  ⟨13,215,559⟩,
  ⟨13,217,273⟩,
  ⟨13,219,5534⟩,
  ⟨13,221,819⟩,
  ⟨13,223,3791⟩,
  ⟨13,225,4442⟩,
  ⟨13,227,6004⟩,
  ⟨13,229,1647⟩,
  ⟨13,231,5252⟩,
  ⟨13,233,7830⟩,
  ⟨13,235,559⟩,
  ⟨13,237,4160⟩,
  ⟨13,239,7374⟩,
  ⟨13,241,4915⟩,
  ⟨13,243,3279⟩,
  ⟨13,245,3214⟩,
  ⟨13,247,4912⟩,
  ⟨13,249,3751⟩,
  ⟨13,251,2155⟩,
  ⟨13,253,5732⟩,
  ⟨13,255,1637⟩,
  ⟨13,257,4613⟩,
  ⟨13,259,7302⟩,
  ⟨13,261,547⟩,
  ⟨13,263,3759⟩,
  ⟨13,265,4302⟩,
  ⟨13,267,4401⟩,
  ⟨13,269,7678⟩]
theorem batch008_checked : batch008.all check = true := by decide
#print axioms batch008_checked
end RectangularH3.ThirdGap.Pointwise
