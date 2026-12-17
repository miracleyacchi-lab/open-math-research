import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch022 : List Cert := [⟨15,450,18568⟩,
  ⟨15,452,23439⟩,
  ⟨15,454,9974⟩,
  ⟨15,456,18573⟩,
  ⟨15,458,6559⟩,
  ⟨15,460,26215⟩,
  ⟨15,462,2185⟩,
  ⟨15,464,6554⟩,
  ⟨15,466,12013⟩,
  ⟨15,468,7122⟩,
  ⟨15,470,850⟩,
  ⟨15,472,29489⟩,
  ⟨15,474,13106⟩,
  ⟨15,476,6173⟩,
  ⟨15,478,22591⟩,
  ⟨15,480,9964⟩,
  ⟨15,482,2201⟩,
  ⟨15,484,20891⟩,
  ⟨15,486,26212⟩,
  ⟨15,488,26349⟩,
  ⟨15,490,4506⟩,
  ⟨15,492,1765⟩,
  ⟨15,494,31710⟩,
  ⟨15,496,4370⟩,
  ⟨15,498,7341⟩,
  ⟨15,500,27486⟩,
  ⟨15,502,1103⟩,
  ⟨15,504,2191⟩,
  ⟨15,506,21236⟩,
  ⟨15,508,9929⟩,
  ⟨15,510,6554⟩,
  ⟨15,512,17012⟩]
theorem batch022_checked : batch022.all check = true := by decide
#print axioms batch022_checked
end RectangularH3.ThirdGap.Pointwise
