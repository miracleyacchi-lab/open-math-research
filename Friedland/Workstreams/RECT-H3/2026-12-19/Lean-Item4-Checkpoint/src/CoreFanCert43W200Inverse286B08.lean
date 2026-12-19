import CoreFanCert43W200Packed302

namespace RectangularH3.FortyEight.SmallWide.Certificate43W200

def blockWords286_8 : List ℕ := [
  0x253000000011900000002d60000000300000000026600000000f300000003c1000000018a00000002a300000001f60000000100000000000700000002540000000235000000018e00000001a1000000031f00000002f5000000009a00000000b3000000035a00000002ed000000022f0000000366000000027d00000003a800000001c100000003b100000003bb00000002ea00000003bd00000001d5000000034e000000020f0000000347000000011600000002cc0000000189000000038e0000000274000000024100000001920000000301000000010300000002460000000264000000023100000000b30000000363000000033800000003b3000000010a000000034000000002c700000003ca00000003aa000000027b000000016a00000001790000000268000000007900000000e400000001d90000000108000000000a]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 14000000 in
theorem blockRead286_8 : ∀ i : Fin 1, blockWords286_8.getD i.val 0 =
    fanRadixWord264 fanSpacedBase265 (fun j : Fin 65 => inverseRows236.digit (64+i.val) j.val) := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 24000000 in
theorem blockSample286_8 : ∀ (i : Fin 1) (j : Fin 65),
    fanSpacedDot265 65 blockWords286_8 entirePivotFastRows271 i.val j.val =
      if 64+i.val=j.val then 1 else 0 := by
  decide +kernel

theorem blockSound286_8 (k : Fin 1) (j : Fin 65) :
    corePackedRowsDot233 65 inverseRows236 pivotCols236 (64+k.val) j.val =
      if 64+k.val=j.val then 1 else 0 := by
  have hr : (List.replicate 64 0 ++ blockWords286_8).getD (64+k.val) 0 =
      blockWords286_8.getD k.val 0 := by
    fin_cases k; rfl
  rw [← fan_spaced_dot_eq265 (by decide : 65≤319) inverseRows236 pivotCols236
    (List.replicate 64 0 ++ blockWords286_8) entirePivotFastRows271
    (64+k.val) j.val (hr.trans (blockRead286_8 k)) (fullColumn272 j)]
  unfold fanSpacedDot265
  rw [hr]
  exact blockSample286_8 k j
#print axioms blockSound286_8

end RectangularH3.FortyEight.SmallWide.Certificate43W200
