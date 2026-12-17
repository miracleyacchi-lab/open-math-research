import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch005 : List Cert := [⟨11,204,1637⟩,
  ⟨11,206,275⟩,
  ⟨11,208,205⟩,
  ⟨11,210,886⟩,
  ⟨11,212,39⟩,
  ⟨11,214,409⟩,
  ⟨11,216,1501⟩,
  ⟨11,218,1645⟩,
  ⟨11,220,894⟩,
  ⟨11,222,1195⟩,
  ⟨11,224,1636⟩,
  ⟨11,226,1654⟩,
  ⟨11,228,139⟩,
  ⟨11,230,854⟩,
  ⟨11,232,1773⟩,
  ⟨11,234,428⟩,
  ⟨11,236,1571⟩,
  ⟨11,238,1229⟩,
  ⟨11,240,594⟩,
  ⟨11,242,1027⟩,
  ⟨11,244,1335⟩,
  ⟨11,246,614⟩,
  ⟨11,248,137⟩,
  ⟨11,250,311⟩,
  ⟨11,252,1741⟩,
  ⟨11,254,1637⟩,
  ⟨11,256,311⟩,
  ⟨11,258,1704⟩,
  ⟨11,260,1398⟩,
  ⟨11,262,969⟩,
  ⟨11,264,1434⟩,
  ⟨11,266,1773⟩]
theorem batch005_checked : batch005.all check = true := by decide
#print axioms batch005_checked
end RectangularH3.ThirdGap.Pointwise
