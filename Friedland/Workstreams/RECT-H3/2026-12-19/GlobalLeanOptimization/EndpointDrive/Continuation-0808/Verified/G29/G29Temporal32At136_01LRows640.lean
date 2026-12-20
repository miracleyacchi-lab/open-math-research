import G29Temporal32At136_01LData
namespace RectangularH3.Krylov.G29Temporal32At136_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem checkedPackedRows640 : checkPackedRowRange 640 64=true := by decide +kernel
#print axioms checkedPackedRows640
end RectangularH3.Krylov.G29Temporal32At136_01L
