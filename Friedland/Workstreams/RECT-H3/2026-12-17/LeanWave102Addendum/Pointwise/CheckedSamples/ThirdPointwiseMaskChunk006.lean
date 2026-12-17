import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch006 : List Cert := [⟨11,268,621⟩,
  ⟨11,270,275⟩,
  ⟨11,272,237⟩,
  ⟨11,274,1612⟩,
  ⟨11,276,155⟩,
  ⟨11,278,968⟩,
  ⟨11,280,1842⟩,
  ⟨11,282,681⟩,
  ⟨11,284,54⟩,
  ⟨11,286,1299⟩,
  ⟨11,288,1637⟩,
  ⟨11,290,886⟩,
  ⟨11,292,155⟩,
  ⟨11,294,886⟩,
  ⟨11,296,1639⟩,
  ⟨11,298,137⟩,
  ⟨11,300,1619⟩,
  ⟨11,302,1709⟩,
  ⟨11,304,547⟩,
  ⟨11,306,429⟩,
  ⟨11,308,1196⟩,
  ⟨11,310,598⟩,
  ⟨11,312,1161⟩,
  ⟨11,314,374⟩,
  ⟨11,316,1773⟩,
  ⟨11,318,168⟩,
  ⟨11,320,415⟩,
  ⟨11,322,1737⟩,
  ⟨11,324,1908⟩,
  ⟨11,326,953⟩,
  ⟨11,328,1079⟩,
  ⟨11,330,1638⟩]
theorem batch006_checked : batch006.all check = true := by decide
#print axioms batch006_checked
end RectangularH3.ThirdGap.Pointwise
