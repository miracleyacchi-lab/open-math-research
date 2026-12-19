import CoreFanCert36W200Packed302

namespace RectangularH3.FortyEight.SmallWide.Certificate36W200

def blockWords286_7 : List ℕ := [
  0x35800000003bc000000034a000000006500000001bd000000032300000002370000000260000000034700000002c3000000001f0000000328000000029200000002eb00000001de00000000db00000000a9000000006f0000000219000000013500000002f600000002ed000000027e00000000270000000147000000022400000000d4000000036f000000017600000002140000000119000000025c00000000a3000000033c000000034e0000000315000000010a00000000be000000034800000000dd00000000bd00000000440000000186000000034d000000027d00000000ab000000007f0000000336000000003e0000000299000000030a000000030a000000031800000000a9000000023a00000001a2000000006f]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 14000000 in
theorem blockRead286_7 : ∀ i : Fin 1, blockWords286_7.getD i.val 0 =
    fanRadixWord264 fanSpacedBase265 (fun j : Fin 57 => inverseRows236.digit (56+i.val) j.val) := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 24000000 in
theorem blockSample286_7 : ∀ (i : Fin 1) (j : Fin 57),
    fanSpacedDot265 57 blockWords286_7 entirePivotFastRows271 i.val j.val =
      if 56+i.val=j.val then 1 else 0 := by
  decide +kernel

theorem blockSound286_7 (k : Fin 1) (j : Fin 57) :
    corePackedRowsDot233 57 inverseRows236 pivotCols236 (56+k.val) j.val =
      if 56+k.val=j.val then 1 else 0 := by
  have hr : (List.replicate 56 0 ++ blockWords286_7).getD (56+k.val) 0 =
      blockWords286_7.getD k.val 0 := by
    (fin_cases k; rfl)
  rw [← fan_spaced_dot_eq265 (by decide : 57≤319) inverseRows236 pivotCols236
    (List.replicate 56 0 ++ blockWords286_7) entirePivotFastRows271
    (56+k.val) j.val (hr.trans (blockRead286_7 k)) (fullColumn272 j)]
  unfold fanSpacedDot265
  rw [hr]
  exact blockSample286_7 k j
#print axioms blockSound286_7

end RectangularH3.FortyEight.SmallWide.Certificate36W200
