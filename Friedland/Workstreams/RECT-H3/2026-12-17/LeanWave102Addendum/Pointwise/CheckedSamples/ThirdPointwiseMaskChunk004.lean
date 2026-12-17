import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch004 : List Cert := [⟨11,140,1636⟩,
  ⟨11,142,51⟩,
  ⟨11,144,141⟩,
  ⟨11,146,1874⟩,
  ⟨11,148,1773⟩,
  ⟨11,150,555⟩,
  ⟨11,152,1453⟩,
  ⟨11,154,1260⟩,
  ⟨11,156,854⟩,
  ⟨11,158,1163⟩,
  ⟨11,160,886⟩,
  ⟨11,162,1639⟩,
  ⟨11,164,169⟩,
  ⟨11,166,447⟩,
  ⟨11,168,1741⟩,
  ⟨11,170,348⟩,
  ⟨11,172,413⟩,
  ⟨11,174,1069⟩,
  ⟨11,176,630⟩,
  ⟨11,178,169⟩,
  ⟨11,180,1307⟩,
  ⟨11,182,1773⟩,
  ⟨11,184,1772⟩,
  ⟨11,186,311⟩,
  ⟨11,188,1637⟩,
  ⟨11,190,1892⟩,
  ⟨11,192,87⟩,
  ⟨11,194,1095⟩,
  ⟨11,196,1334⟩,
  ⟨11,198,749⟩,
  ⟨11,200,1330⟩,
  ⟨11,202,1261⟩]
theorem batch004_checked : batch004.all check = true := by decide
#print axioms batch004_checked
end RectangularH3.ThirdGap.Pointwise
