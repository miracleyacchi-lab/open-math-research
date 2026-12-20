import G29Temporal32At104_01LData
namespace RectangularH3.Krylov.G29Temporal32At104_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem checkedPackedRows960 : checkPackedRowRange 960 64=true := by decide +kernel
#print axioms checkedPackedRows960
end RectangularH3.Krylov.G29Temporal32At104_01L
