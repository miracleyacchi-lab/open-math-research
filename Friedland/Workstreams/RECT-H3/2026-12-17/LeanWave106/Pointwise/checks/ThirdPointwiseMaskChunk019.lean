import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch019 : List Cert := [⟨15,258,26221⟩,
  ⟨15,260,7213⟩,
  ⟨15,262,25130⟩,
  ⟨15,264,19695⟩,
  ⟨15,266,13810⟩,
  ⟨15,268,16676⟩,
  ⟨15,270,22975⟩,
  ⟨15,272,9590⟩,
  ⟨15,274,18569⟩,
  ⟨15,276,22939⟩,
  ⟨15,278,26214⟩,
  ⟨15,280,2185⟩,
  ⟨15,282,6430⟩,
  ⟨15,284,25189⟩,
  ⟨15,286,4379⟩,
  ⟨15,288,2450⟩,
  ⟨15,290,29377⟩,
  ⟨15,292,3278⟩,
  ⟨15,294,6553⟩,
  ⟨15,296,17295⟩,
  ⟨15,298,28516⟩,
  ⟨15,300,26213⟩,
  ⟨15,302,21259⟩,
  ⟨15,304,26212⟩,
  ⟨15,306,9965⟩,
  ⟨15,308,4379⟩,
  ⟨15,310,1637⟩,
  ⟨15,312,30590⟩,
  ⟨15,314,5426⟩,
  ⟨15,316,2285⟩,
  ⟨15,318,28086⟩,
  ⟨15,320,1207⟩]
theorem batch019_checked : batch019.all check = true := by decide
#print axioms batch019_checked
end RectangularH3.ThirdGap.Pointwise
