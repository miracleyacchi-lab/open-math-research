import G29Temporal32At104_01LData
namespace RectangularH3.Krylov.G29Temporal32At104_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem checkedPackedRows128 : checkPackedRowRange 128 64=true := by decide +kernel
#print axioms checkedPackedRows128
end RectangularH3.Krylov.G29Temporal32At104_01L
