import BandArmNWords1522
namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M0R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x9995af2b8f3a2bca09ed9bea263b1414d585e03bd6606fa91cf15653cb96b3c0697c43268a6d447e5f7ac,0xac2fc56cc84ca1e6303a08cf1312f61ea2ae8e223326df9b0f0827713d98aa8cbc834b77c56c07a737403,0x92be16c4b5c8f3db073cc4b8ea2c8bb13c594f3107baf6151fae97dca3150724a0c81c75ab993844a6c86,0xe238b3c8912922946b6b203469cce08163e3650c82d2f1d068df13da4d861ba14f8e080bb05cac7173baf,0x2a0000000043c000000000000000cd00000000000000000000000000000000000003eb0000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b49262b30e693d9554bec56c54974a6d31b2ca36cc194]
private def quoData : Array Nat := #[0x80012a011a00cf00e400af019e00e80123008901a701820151014600cb00cb01990083007b01aa00ba022301b4017c00a3013f0180011b0020013a0106010e01b00166,0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000,0x180064009f001e009f00340003006f007900b6001a00b5004d0054004800620094004c0098005c008c0047009000900013003e00b90075002a00a600bc0014006a008e,0x50002f0017001000a50003007800290018005a0054002a00290082002f005f009a0044009c006d0021005d005a0006002b003700990008001f0059008f000a006d0087,0x0,0x10000000000000000000000000000000000000000000100000000000000000000]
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
end M0R12
end RectangularH3.BandCoordinate1522
