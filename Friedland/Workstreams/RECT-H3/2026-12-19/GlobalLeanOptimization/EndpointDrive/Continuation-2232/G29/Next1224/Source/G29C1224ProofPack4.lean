import G29C1224Data
namespace RectangularH3.Krylov.G29Temporal32At1192_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem checkedPackedRows1024 : checkPackedRowRange 1024 17=true := by decide +kernel
#print axioms checkedPackedRows1024
end RectangularH3.Krylov.G29Temporal32At1192_01L
namespace RectangularH3.Krylov.G29Temporal32At1192_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem obsSubtotal1024 :
    ((List.range' 1024 17).foldl (fun a j => a+getObs j*X j) 0) = 0x2d5464003d240c003c96840049d13b003958e0004a4103003cc360004100a3005358e1004abc5a0043f144005996f9004173680032a9de0032cccf002a4482003482fe004c3c02004221d3004c4f63003855f8003cc418004751e7003852a60047a3cd003b11dd003d0fcf003334cd00391370002b13f0003bbbb40029c90f := by
  decide +kernel
#print axioms obsSubtotal1024

end RectangularH3.Krylov.G29Temporal32At1192_01L
