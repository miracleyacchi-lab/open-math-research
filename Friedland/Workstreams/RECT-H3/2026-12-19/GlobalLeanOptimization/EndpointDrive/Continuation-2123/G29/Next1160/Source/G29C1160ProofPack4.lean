import G29C1160Data
namespace RectangularH3.Krylov.G29Temporal32At1128_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem checkedPackedRows1024 : checkPackedRowRange 1024 17=true := by decide +kernel
#print axioms checkedPackedRows1024
end RectangularH3.Krylov.G29Temporal32At1128_01L
namespace RectangularH3.Krylov.G29Temporal32At1128_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem obsSubtotal1024 :
    ((List.range' 1024 17).foldl (fun a j => a+getObs j*X j) 0) = 0x48d169003cb9b600414d06003f70c8002e433800305cab0041c7e300411d1f004535520039552c002edb64003b31020048f2350042b97a0044ac9b0040aa2b0035d6e5003a917c003d7439003874f7003930ac0055479d003184e10048a3940044846d0043fe0f00207867002fdb1c00408deb0046f7530037d76d0039cd6a := by
  decide +kernel
#print axioms obsSubtotal1024

end RectangularH3.Krylov.G29Temporal32At1128_01L
