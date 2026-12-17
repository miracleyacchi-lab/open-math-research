import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch016 : List Cert := [⟨14,209,10532⟩,
  ⟨14,210,9453⟩,
  ⟨14,211,15326⟩,
  ⟨14,212,4644⟩,
  ⟨14,213,1599⟩,
  ⟨14,214,1179⟩,
  ⟨14,215,17⟩,
  ⟨14,216,1068⟩,
  ⟨14,217,2510⟩,
  ⟨14,218,3519⟩,
  ⟨14,219,12053⟩,
  ⟨14,220,13932⟩,
  ⟨14,221,3231⟩,
  ⟨14,222,5547⟩,
  ⟨14,223,8452⟩,
  ⟨14,224,9417⟩,
  ⟨14,225,9182⟩,
  ⟨14,226,10614⟩,
  ⟨14,227,1587⟩,
  ⟨14,228,14061⟩,
  ⟨14,229,7662⟩,
  ⟨14,230,1032⟩,
  ⟨14,231,207⟩,
  ⟨14,232,3483⟩,
  ⟨14,233,11028⟩,
  ⟨14,234,13416⟩,
  ⟨14,235,10939⟩,
  ⟨14,236,7353⟩,
  ⟨14,237,1557⟩,
  ⟨14,238,1161⟩,
  ⟨14,239,2510⟩,
  ⟨14,240,10578⟩]
theorem batch016_checked : batch016.all check = true := by decide
#print axioms batch016_checked
end RectangularH3.ThirdGap.Pointwise
