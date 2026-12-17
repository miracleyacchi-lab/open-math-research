import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch009 : List Cert := [⟨13,271,143⟩,
  ⟨13,273,4640⟩,
  ⟨13,275,7606⟩,
  ⟨13,277,43⟩,
  ⟨13,279,5188⟩,
  ⟨13,281,5461⟩,
  ⟨13,283,2907⟩,
  ⟨13,285,1230⟩,
  ⟨13,287,4401⟩,
  ⟨13,289,3487⟩,
  ⟨13,291,623⟩,
  ⟨13,293,4368⟩,
  ⟨13,295,5598⟩,
  ⟨13,297,551⟩,
  ⟨13,299,4097⟩,
  ⟨13,301,5526⟩,
  ⟨13,303,1701⟩,
  ⟨13,305,2255⟩,
  ⟨13,307,4436⟩,
  ⟨13,309,6522⟩,
  ⟨13,311,383⟩,
  ⟨13,313,4368⟩,
  ⟨13,315,7326⟩,
  ⟨13,317,823⟩,
  ⟨13,319,16⟩,
  ⟨13,321,3278⟩,
  ⟨13,323,4977⟩,
  ⟨13,325,3550⟩,
  ⟨13,327,3206⟩,
  ⟨13,329,6036⟩,
  ⟨13,331,3003⟩,
  ⟨13,333,4913⟩]
theorem batch009_checked : batch009.all check = true := by decide
#print axioms batch009_checked
end RectangularH3.ThirdGap.Pointwise
