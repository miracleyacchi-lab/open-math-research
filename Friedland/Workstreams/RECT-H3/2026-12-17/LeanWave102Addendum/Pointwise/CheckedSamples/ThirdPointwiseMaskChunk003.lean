import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch003 : List Cert := [⟨10,118,186⟩,
  ⟨10,119,165⟩,
  ⟨10,120,549⟩,
  ⟨10,121,495⟩,
  ⟨10,122,438⟩,
  ⟨10,123,534⟩,
  ⟨10,124,3⟩,
  ⟨10,125,990⟩,
  ⟨10,126,155⟩,
  ⟨10,127,330⟩,
  ⟨10,128,611⟩,
  ⟨10,129,363⟩,
  ⟨10,130,734⟩,
  ⟨10,131,534⟩,
  ⟨10,132,294⟩,
  ⟨10,133,990⟩,
  ⟨11,108,397⟩,
  ⟨11,110,1435⟩,
  ⟨11,112,1638⟩,
  ⟨11,114,749⟩,
  ⟨11,116,283⟩,
  ⟨11,118,749⟩,
  ⟨11,120,1644⟩,
  ⟨11,122,411⟩,
  ⟨11,124,1736⟩,
  ⟨11,126,1846⟩,
  ⟨11,128,697⟩,
  ⟨11,130,1078⟩,
  ⟨11,132,1303⟩,
  ⟨11,134,589⟩,
  ⟨11,136,1298⟩,
  ⟨11,138,237⟩]
theorem batch003_checked : batch003.all check = true := by decide
#print axioms batch003_checked
end RectangularH3.ThirdGap.Pointwise
