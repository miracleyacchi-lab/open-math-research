import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch020 : List Cert := [⟨15,322,6585⟩,
  ⟨15,324,21876⟩,
  ⟨15,326,11369⟩,
  ⟨15,328,6171⟩,
  ⟨15,330,18604⟩,
  ⟨15,332,6639⟩,
  ⟨15,334,4498⟩,
  ⟨15,336,16484⟩,
  ⟨15,338,30582⟩,
  ⟨15,340,275⟩,
  ⟨15,342,2221⟩,
  ⟨15,344,29526⟩,
  ⟨15,346,28399⟩,
  ⟨15,348,6857⟩,
  ⟨15,350,25426⟩,
  ⟨15,352,25189⟩,
  ⟨15,354,13115⟩,
  ⟨15,356,21012⟩,
  ⟨15,358,20735⟩,
  ⟨15,360,12014⟩,
  ⟨15,362,19097⟩,
  ⟨15,364,22943⟩,
  ⟨15,366,9846⟩,
  ⟨15,368,2189⟩,
  ⟨15,370,6558⟩,
  ⟨15,372,26341⟩,
  ⟨15,374,3240⟩,
  ⟨15,376,4406⟩,
  ⟨15,378,29741⟩,
  ⟨15,380,3390⟩,
  ⟨15,382,8738⟩,
  ⟨15,384,17615⟩]
theorem batch020_checked : batch020.all check = true := by decide
#print axioms batch020_checked
end RectangularH3.ThirdGap.Pointwise
