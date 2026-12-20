import G29Temporal32At168_01LData
namespace RectangularH3.Krylov.G29Temporal32At168_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem checkedPackedRows384 : checkPackedRowRange 384 64=true := by decide +kernel
#print axioms checkedPackedRows384
end RectangularH3.Krylov.G29Temporal32At168_01L
