import CoreFanCert42W200Packed302

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200

def blockWords286_8 : List ℕ := [
  0x36e000000000e00000002ba0000000164000000014b00000002bb000000000d00000002b1000000003300000003b900000000d500000001e7000000014400000002b3000000031f000000019a00000003bd00000002f70000000216000000013d00000001dc00000001bb00000000b400000002ff00000002c8000000006f000000026400000001f000000000f4000000019200000002e100000002d300000000fe00000000c6000000024e000000018d000000006200000001c1000000012300000002bb000000023b00000002ec000000025e0000000154000000020200000003360000000343000000000900000001ae0000000088000000024a00000002ce000000001000000003890000000370000000023b000000002400000001bd00000002260000000333000000016d000000025000000001e700000002070000000324]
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

end RectangularH3.FortyEight.SmallWide.Certificate42W200
