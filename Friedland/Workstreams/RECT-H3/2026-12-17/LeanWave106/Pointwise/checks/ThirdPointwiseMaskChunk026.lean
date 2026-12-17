import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch026 : List Cert := [⟨16,148,5964⟩,
  ⟨16,149,27062⟩,
  ⟨16,150,51171⟩,
  ⟨16,151,55787⟩,
  ⟨16,152,18796⟩,
  ⟨16,153,2271⟩,
  ⟨16,154,4827⟩,
  ⟨16,155,65⟩,
  ⟨16,156,5704⟩,
  ⟨16,157,24982⟩,
  ⟨16,158,2019⟩,
  ⟨16,159,55754⟩,
  ⟨16,160,60854⟩,
  ⟨16,161,35951⟩,
  ⟨16,162,23407⟩,
  ⟨16,163,63422⟩,
  ⟨16,164,1128⟩,
  ⟨16,165,406⟩,
  ⟨16,166,5835⟩,
  ⟨16,167,20938⟩,
  ⟨16,168,42714⟩,
  ⟨16,169,35939⟩,
  ⟨16,170,39789⟩,
  ⟨17,104,37430⟩,
  ⟨17,106,27866⟩,
  ⟨17,108,18634⟩,
  ⟨17,110,49585⟩,
  ⟨17,112,119732⟩,
  ⟨17,114,61167⟩,
  ⟨17,116,18587⟩,
  ⟨17,118,4645⟩,
  ⟨17,120,105398⟩]
theorem batch026_checked : batch026.all check = true := by decide
#print axioms batch026_checked
end RectangularH3.ThirdGap.Pointwise
