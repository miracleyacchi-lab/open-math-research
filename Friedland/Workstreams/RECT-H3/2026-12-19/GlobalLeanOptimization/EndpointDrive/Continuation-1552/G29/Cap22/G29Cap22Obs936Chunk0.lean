import G29Cap22Defs936
namespace RectangularH3.Krylov.G29Temporal32At904_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem observer_chunk0_936 :
    ((List.range' 0 64).foldl (fun a j => a+getObs j*X j) 0) = 0x10b163f011ccbe700e0685400e1138800fbdabc00f8b17100ec0a1000fc23310112696e011620290105a4b900dece1200f8bdbc011f0b23010bfe92010365d401039ecd00f6891f00fd4e3b01004501010b022400de9544011b1f7400f5afa901165465011eb826012a56c0011f14cb01027862011fceeb00ddd66500f7ea75 := by
  decide +kernel
#print axioms observer_chunk0_936
end RectangularH3.Krylov.G29Temporal32At904_01L
