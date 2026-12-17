import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch012 : List Cert := [⟨13,463,1775⟩,
  ⟨13,465,5284⟩,
  ⟨13,467,3990⟩,
  ⟨13,469,623⟩,
  ⟨13,471,4176⟩,
  ⟨13,473,7390⟩,
  ⟨13,475,4919⟩,
  ⟨14,84,9417⟩,
  ⟨14,86,10614⟩,
  ⟨14,88,14061⟩,
  ⟨14,90,1032⟩,
  ⟨14,92,3483⟩,
  ⟨14,93,11028⟩,
  ⟨14,94,13416⟩,
  ⟨14,95,10939⟩,
  ⟨14,96,7353⟩,
  ⟨14,97,1557⟩,
  ⟨14,98,1161⟩,
  ⟨14,99,2510⟩,
  ⟨14,100,10578⟩,
  ⟨14,101,8753⟩,
  ⟨14,102,12909⟩,
  ⟨14,103,15326⟩,
  ⟨14,104,13029⟩,
  ⟨14,105,543⟩,
  ⟨14,106,2331⟩,
  ⟨14,107,2324⟩,
  ⟨14,108,14448⟩,
  ⟨14,109,10922⟩,
  ⟨14,110,11997⟩,
  ⟨14,111,4859⟩,
  ⟨14,112,5676⟩]
theorem batch012_checked : batch012.all check = true := by decide
#print axioms batch012_checked
end RectangularH3.ThirdGap.Pointwise
