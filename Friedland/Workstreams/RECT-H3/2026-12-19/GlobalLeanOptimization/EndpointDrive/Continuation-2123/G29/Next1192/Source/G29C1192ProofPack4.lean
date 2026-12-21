import G29C1192Data
namespace RectangularH3.Krylov.G29Temporal32At1160_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem checkedPackedRows1024 : checkPackedRowRange 1024 17=true := by decide +kernel
#print axioms checkedPackedRows1024
end RectangularH3.Krylov.G29Temporal32At1160_01L
namespace RectangularH3.Krylov.G29Temporal32At1160_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem obsSubtotal1024 :
    ((List.range' 1024 17).foldl (fun a j => a+getObs j*X j) 0) = 0x42b5950034d80d003e344700445e50003011da003992f0002f8c64003c4ade00483f7a0050b78b004ea50a003106ca003f5dbd00323abd003968e7003b9f3000302d18003f3490003ae4a3004113e5002d1a24002eb638004358c3003d0db500378f0d004055f800233e3d003f177c003770180037aba600382d4e003b523e := by
  decide +kernel
#print axioms obsSubtotal1024

end RectangularH3.Krylov.G29Temporal32At1160_01L
