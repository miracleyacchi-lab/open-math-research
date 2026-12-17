import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch018Rfl : List Cert := [⟨15,109,11627⟩,
  ⟨15,111,462⟩,
  ⟨15,113,1057⟩,
  ⟨15,115,14798⟩,
  ⟨15,117,22197⟩,
  ⟨15,118,10185⟩,
  ⟨15,206,15481⟩,
  ⟨15,208,22583⟩,
  ⟨15,210,26220⟩,
  ⟨15,212,11501⟩,
  ⟨15,214,20883⟩,
  ⟨15,216,18020⟩,
  ⟨15,218,30591⟩,
  ⟨15,220,4378⟩,
  ⟨15,222,741⟩,
  ⟨15,224,29662⟩,
  ⟨15,226,2459⟩,
  ⟨15,228,6317⟩,
  ⟨15,230,27482⟩,
  ⟨15,232,1095⟩,
  ⟨15,234,2187⟩,
  ⟨15,236,21172⟩,
  ⟨15,238,1737⟩,
  ⟨15,240,2458⟩,
  ⟨15,242,16948⟩,
  ⟨15,244,6527⟩,
  ⟨15,246,4370⟩,
  ⟨15,248,2285⟩,
  ⟨15,250,14198⟩,
  ⟨15,252,26359⟩,
  ⟨15,254,3245⟩,
  ⟨15,256,4982⟩]
theorem batch018Rfl_checked : batch018Rfl.all check = true := rfl
#print axioms batch018Rfl_checked
end RectangularH3.ThirdGap.Pointwise
