import BandArmNWords1522
namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M0R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0xa8000000010f00000000000000000000000000000000000000000000000000003eb000000019200000,0xde26c9417b9d394dfeeed8d46ede347670c8c4063a7b1f31257d1260f6594bedd5babd32e76f30a8f3662,0xe9d7ea50fdf9f89320674da80644b00f19e12ab403ad0c19b31f0346db0303dd14d3255842c22fbac39d3,0xd79e4ccba0c16da96235c65610af7cba3c06890e48c1397104aeb3d37053ea755b54ab575ea9cf378311e,0x2a0000000043c0000000003a40000000000000000000000000003ef000000000000000000000000000000,0x7b9bd3ee1fe220106ef742f5c73be5cdb64f4d4e2b37a8a5722babcc7abceabc09b3e8639233da615e6c4]
private def quoData : Array Nat := #[0x0,0x18b0171009b011a00ff010301860194020300ba01f40236018700ec014b015c014f017d00d4019201ad0211016e02200148009601fe01c50183020b00ce00a0008d0140,0x60016000d0018000a00100017001d0013001600000011000f001f0003000a000c00020016001c0007000300070011000d001d0007000700090003001a0010000e0018,0x100000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000,0x0,0x18f00730042006c01ab00400161016100c10102005200ba0027017100380076008c011e013400a4005b0108003d006a015a001f000f00f00181001e0071017d0066011b]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 0 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 0 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 0 (row i)) nn res quo word words_read
    (fun i => raw_fit 0 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M0R18
end RectangularH3.BandCoordinate1522
