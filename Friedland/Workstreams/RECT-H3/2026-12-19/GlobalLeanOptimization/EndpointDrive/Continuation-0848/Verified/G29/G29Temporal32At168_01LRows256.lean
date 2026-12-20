import G29Temporal32At168_01LData
namespace RectangularH3.Krylov.G29Temporal32At168_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem checkedPackedRows256 : checkPackedRowRange 256 64=true := by decide +kernel
#print axioms checkedPackedRows256
end RectangularH3.Krylov.G29Temporal32At168_01L
