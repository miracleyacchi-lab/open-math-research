import BandArmNWords1522
import BandArmPhysicalRead1522
import BandMixedData1522
import BandNormalizedKernelBridge1200

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M11R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0xa93ab025f6bbab491eddd4234f11792c95139d1cb07ec6441f1ecc93bef6c99de6f25377bbad8c81fc16e,0xf08d6dc46fec339a11fdb2cc69d9e1b56032a9ec77c9262f02d3d1a7ffb9e738d49de000e909743dcc40b,0x8692c7f30cf7375a43f0ce058cdfe3d8c3f4cc5f4a981639588615dea5f0046f5424b82d00d81f9b12b46,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe85c0fab0b,0x36cf3a203f80000000,0x43b1d82400000000000000000]
private def quoData : Array Nat := #[0x2e4037904fb020804d6013a028e049804830472024305a00490038b03c303d204a002a305e103c905e504c5056605f6036b037a053b03e1008205c706fa02dd053004b0,0x4b30294058a06c907c5051c04b801d4064307b503380622044206f6058a074602e4058304f704b001b30369055d03f1040506c30509059d084905cf05fd044104e3071b,0x47b03370176020404fe01ff058704ce03d0030703e2047e01ff04d30177024503f403e702fc042f01fc058802ce034d03a301260348042e04a6028401a703fb022a0485,0x100000000,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 11 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 11 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 11 (row i)) nn res quo word words_read
    (fun i => raw_fit 11 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M11R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M11R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0xeeb7163f1d0000000000000000000000000,0x43bce8240100000000000000000000000000000000000,0x63e203fb99000000000000000000000000000000000000000000000,0xeeb7163d970000000000000000000000000000000000000000000000000000000,0xdc76c8831d00000000000000000000000000000000000000000000000000000000000000000,0xdc76c88001000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 11 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 11 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 11 (row i)) nn res quo word words_read
    (fun i => raw_fit 11 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M11R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M11R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0xc5d4b66e58fc1f61a160457985f898afc6fe3f30a20b2840f97c2c647f4912868c813b6316a4fe1d92cc1,0xac2fc56cc84ca1e6322008cf1312f61ea2ae8e223326df9b0f0827713ea8aab8ec834b77c56c07a737403,0x7f5823644a1729e0dc90df581e356ee1d3c460aee382e990f5f23a1ac0ad6ef984c7ccb5e03146989ea73,0x7ee43bedc5e349bb2b340b7ade694b4b2938917a6f0d1bf9de36e21aa5179ba94a857417d86eb6b6f999e,0xe3c0000000bd40000000000000010400000000000000000000000000000000000001f80000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b493c2b30e693d9554bec56c54974aecb1b2ca36f0594]
private def quoData : Array Nat := #[0xc6022e01f50152019d0153031101a7020600f9032402df0244026b015f0167031300fd00bc034a013303e8032b02a00105023e02df0201003d023401b801e2030502c0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10700ec0153015e025800dc001100cc016d0269007d01ca018501b401aa021a01bc0190016600dd00da01dd01e0016f008101600293021401d5021901c9002400f4018f,0x7500450021001700ef000500ae003c00230083007a003d003c00bd0044008a00e0006300e2009e0031008700830009003e005000df000c002d008200cf000e009e00c5,0x0,0x10000000000000000000000000000000000000000000000000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 11 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 11 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 11 (row i)) nn res quo word words_read
    (fun i => raw_fit 11 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M11R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M11R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x38f00000002f500000000000000000000000000000000000000000000000000001f8000000022300000,0x13c2ca182e971f13ffb7b3f3fbc77d075617463775d05d9ac40e33c325fc0543c1ac557ae7aa0f6c385a6,0x7d77091ff27fec609427503b41925cfe9025fc437de39d246f49301fa506a6217051fc6c00f88937f1ad,0xd79e4ccba0c16da96235c6561dc77cc7fc06890e48c1397104aeb3d7b053ea755b54ab575ea9cf378311e,0xe3c0000000bd40000000002f900000000000000000000000000010e000000000000000000000000000000,0x8289b820e61e7987b73dbe09fb25bdbf31a09d8824c33dd67644d3cdce2894d9abe46ad5f7b4319c2d183]
private def quoData : Array Nat := #[0x0,0x317033e0252025e02bb032c0361032404e2025b052a059c02e20317032103d2030803c00236044203bd03d50366053603bc014d0513042303e8051102a2017f01390348,0x61014f00c7016500a000fa015801ac011f0150000100fe00d801ca0028009800a400230150019f0065002d006400fd00b501ad006700720083002c018200f400d20164,0x0,0x0,0x412012201c2022d04c80166042202d502bb03450117027500d803a1013701db01180310035a01f000f3021401530121033301990036027a0485010d01db0447023803ba]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 11 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 11 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 11 (row i)) nn res quo word words_read
    (fun i => raw_fit 11 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M11R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M11Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0xa900003ab00000240001f60000bb80002b4000091c0002dd0000d400002340000f1000017900002c8000151000039c00011c0000b040003ec000064400001f00001ec0000c900003bc0002f60000c980001de00006f000025300007780003ba0000d8c0000810000fc000016e,0xf080000d60000dc400006f0000ec00003390000a100001fd0000b2c0000c600009d80001e10000b5400020300002a80001ec000077c000092000062c0003020000d3c00011a00007fc0003b90000e7000038d000049c0001e0000000c000290000097400003d0000cc400000b,0x86800012c00007f000030c0000f700003750000a400003f00000ce00000580000cdc0003e30000d8c00003f00004cc00005f00004a80001810000638000158000086000015d0000ea40001f000000440002f500004240000b800002d000000d000081c00039b0000128000346,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e840001c00000fa800030b,0x36c0000f3800022000003f80000000000000000000,0x43800031d0000824000000000000000000000000000000000000000000000,0xee8000371000063c00031d00000000000000000000000000000000000000000000000000000000000000000,0x4380003ce00008240000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x63c00022000003f8000399000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xee8000371000063c00019700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xdc400036c000088000031d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xdc400036c0000880000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc5c00014b000066c0002580000fc00001f600001a0000160000045400039800005f80000980000afc00006f0000e3c0003300000a200000b200008400000f900007c00002c6000047c00034900001280000680000c8000013b000063000016a00004fc00021d000092c0000c1,0xac00002fc000056c0000c800004c800021e0000630000220000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0002a80000aa800038e0000c8000034b000077c0000560000c040003a70000374000003,0x7f4000182000036400004a000017000029e00000dc0000900000df40001810000e3400016e0000e1c00013c00004600000ae0000e3800002e00009900000f50000f200003a10000ac00000ad00006ec00039800004c40003cc0000b5c000203000014400029800009e8000273,0x7ec0002430000bec0001c50000e3400009b0000b2800033400000b40003ad0000e6800014b00004b0000293000089000017a00006f00000d10000bf80001de000036c0002210000aa400011700009b80002940000a84000174000017c0001860000eb40002b60000f9800019e,0xe3c00000000000000000000000bd4000000000000000000000000000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f800000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800013c00002b000030e00006900003d900005540000be0000c540002c5000049400034a0000ec800031b00002c80002360000f04000194,0x38f000000000000000000000002f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8000000000000000000000002230000000000000,0x13c00002c0000a1800002e00009700001f100003fc0003b70000b3c00033f0000bc400037d00000740001610000744000237000075c0001050000d980002c400000e000033c00003240001fc000005400003c00001ac00005500007ac00027a0000a0c00036c00003840001a6,0x7c00017700000900001ff000027c0003ec0000608000142000075000003b00004180001250000cfc000290000025c0003c4000037c0001e300009d00002460000f4800013000001f800025000006a4000221000070400011f0000c6c0000000000f8800009300007f00001ad,0xd780001e40000cc80003a00000c140002da00009600002350000c640001610000dc400037c0000c7c0003c0000068800010e000048c00001300009700001040000ae800033d00007b00000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0xe3c00000000000000000000000bd4000000000000000000000000000002f900000000000000000000000000000000000000000000000000000000000000000000000000010e000000000000000000000000000000000000000000000000000000000000000000000000000000,0x82800009b00008200000e600001e400039800007b400033d0000be000009f0000b240001bd0000bf000031a000009c000188000024c0000330000dd4000276000044c00013c0000dcc000228000094c00019a0000be400006a0000d5c00037b000043000019c00002d0000183]
def rd : Array Nat := #[0xaf41883800e0ce86b000a98ea41c0086c0000000000000000000000000000000000000000000000000001,0x7490a24000f6fb72a000987bb2a400d800000000000000000000000000000000000000000000000000400,0x793b55f00010006b5800faa0e628008600000000000000000000000000000000000000000000000100000,0x87f673e800c597383400ab207f9c00c0c0000000000000000000000000000000000000000000040000000,0xa254967400e0fc1ea000e8995900008840000000000000000000000000000000000000000010000000000,0x9d1b26c400123d077800ee1df5ac000ac0000000000000000000000000000000000000004000000000000,0xc308d0300062c05284006793a3040026c0000000000000000000000000000000000001000000000000000,0xabcf03ec00d37440bc0017ca501000c940000000000000000000000000000000000400000000000000000,0xa744937800a8024b9000c41f51bc005a00000000000000000000000000000000100000000000000000000,0x2be972ec00daa5ded80049920c3800bf80000000000000000000000000000040000000000000000000000,0xe67c1b20002c677d9c002b75f334004380000000000000000000000000010000000000000000000000000,0xa28b7bec00318b94e000c15754b800bc00000000000000000000000004000000000000000000000000000,0xe200000000b8c0000000001c7000000000000000000000000000001000000000000000000000000000000,0xb6c641780099268bdc0001be758c005580000000000000000000400000000000000000000000000000000,0x306679d00091721280009cadb9f4009c00000000000000000100000000000000000000000000000000000,0xf9b108e40075369e340048848b74003540000000000000040000000000000000000000000000000000000,0xce680ebc00cedfb420002d29f6f000bf40000000000010000000000000000000000000000000000000000,0x76d48dcc007bf2bf3800701dcdcc00a280000000004000000000000000000000000000000000000000000,0x13781af400eeebb9140099e36350005c40000001000000000000000000000000000000000000000000000,0x25c0855000930a592800dde0a7cc0094c0000400000000000000000000000000000000000000000000000,0x7461e038000e83e70c000f2644240041c0100000000000000000000000000000000000000000000000000,0x81b900e8010000000000000000000000000000000000000000000000000000000,0xb063746c0100000000000000000000000000000000000000000000000000000000000000000,0xdc76c88001000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x9fea3b466ecd8abdbb40b1880b6737025476c7cd9023f37f3366cce59cd7,0x5f3965e2783dcee07d16ee340afeef0d20aa4b6d8bbd23d773b1698b57c8,0xcde0c01dec256f4e6da3d3f8aa2b10e0557aa39f87efe77093ed0510d1d5,0x1525ff30343446036b95fafc4b4dec552aafaaa5efd15bb603448999982d,0xf561db3de76a5681734bb788399235d71216b396cebafe7a2bac95fd6ade,0x1d24f5d34a1820c8201799ba466e8641c641e347c90a6f99394b784eaaa0,0x5389094dc38b6b3be92c59146bf02e8eb8747c5dbba1619183d973f60202,0x91bc4e901ef8dcc636d0762982717742809f9117b7a82bcc53828dc73483,0x14046103a0f21a4b0e7751ce3c799eef73b68b243c8649b39d79f6a1627d,0x4ec0b5bcaa5e27e96366e6e68c1bbe8dfdbc7a3f1de72063c620949f83ee,0x7780ce207959472bd8a18105ca1689a3e2cb9c7bdf3bebc6b0029ab92bd4,0x8ee57666fa28265f323ae7d7048fecb33b1215262b21916869b34eb78424,0x3aa0000000000000000000000000000000000000000000000000000000,0xf4cf5162a5cb02d936d62a2cfc7f2159a243962e87ea81d7a72b4a9b37c0,0x909d184829e8b3d7febe2de333612c86eb8ee1eed76f651862468b895328,0xde0cd2c14221844f7b0723c69f163667030cb5b7fa1e2ee77efa5e5cac4f,0x3f338459e272bc81e9570d9e45b13f799ba3d50468a1ce2779cf2e43433,0xbb4b0c9c83ced302f311a8da17040e12de5435c60bdc489b425a7318a5df,0xcc003e5032b7af48f43e91110377d0ad215625cdac4b8156490eaa12c0d,0x7cf92c1e68b0902c4eb3c3c76e3cf99a5ccf91a1a1e6e7dcad923c14fa28,0xdb464c6da668a20b497c24429b4c45b8fa248244d8f4ae28a65cba626491,0x1dc0000000000000000000000,0x2790000000000000000000000000,0x4000000000000000000000000000]
def aw (i : Fin 24) : Nat := ad[i.val]!
def am (i : Fin 24) (k : Fin 34) : Nat := (aw i >>> (26*k.val)) % 67108864
def res (i : Fin 24) (k : Fin 34) : Nat := (rd[i.val]! >>> (10*k.val)) % 1024
def u (i j : Fin 24) : Nat := (ud[i.val]! >>> (10*j.val)) % 1024
theorem aw_read : ∀ i : Fin 24, pack beta (List.ofFn (am i)) = aw i := by decide +kernel
theorem am_bound : ∀ (i : Fin 24) (k : Fin 34), am i k ≤ 1023 := by decide +kernel
theorem res_bound : ∀ i k, res i k < 1009 := by decide +kernel
private def p : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,26,30,21,23,24,25,27,28,29,31,32,33]
private def ip : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,24,21,25,26,27,22,28,29,30,23,31,32,33]
def idx (i : Fin 34) : Fin 34 := ⟨p[i.val]! % 34, Nat.mod_lt _ (by decide)⟩
def invIdx (i : Fin 34) : Fin 34 := ⟨ip[i.val]! % 34, Nat.mod_lt _ (by decide)⟩
private theorem l : ∀ i, invIdx (idx i) = i := by decide +kernel
private theorem r : ∀ i, idx (invIdx i) = i := by decide +kernel
def ce : Fin 24 ⊕ Fin 10 ≃ Fin 34 := finSumFinEquiv.trans (Equiv.mk idx invIdx l r)
end RectangularH3.BandCoordinate1522.M11Norm

namespace RectangularH3.BandCoordinate1522.M11Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M11Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0x10bb0e2c11a00cd712ec11780e8112350fce0f5c11050ff910a810e00cf112810d2d09cb12b10eaa0e2314a80cdc0ee80f7c10640ead0e4110e2105a118810fc104b09ce,0x141910680f440cf916af15720f27144f1420123d14b6118713a610bd0e1a111d0ff90c28138d0c8312dd152810d512a8116614320f39112c0f6f0f6e14d310a513a40c4c,0x11ef15290fa60ba10eed11d20b8710a011040eef10bd0e2f12170f530c3a11440f78099711850c640f9b152d0f240dd6105311e70e460fbf0f320e150f75108612a60baf,0x114e0c6310d6097511ba0eea0d9c0e5e0f530fb310c50e0a0e660e5a0b6c0bc90c48082a103a0a2f0cd410df0bb409fe0ea0127c0d6e0d170a6b0c790d6c0ea90e5407b5,0x14a6116c13ec0c3113441429105213a2124c0e9d128710e4121112930c4b10ca0d2a0b5713870d16105712e00fcf11a8125813e910640cdc0d99109e13330f4411220a22,0x12f110a00d690cd2135e145e0c841022114f0c66128a0ea513ad0dcd0b34100f0f630c0d10e80c8c111210f90e2d0f0c107a16330eb10fc60d660c9511100f9b12010b82]
def q (i : Fin 6) (k : Fin 34) := (qd[i.val]! >>> (16*k.val)) % 65536
private theorem checks : ∀ (i : Fin 6), (∑ j : Fin 24, u (row i) j * aw j) =
    pack beta (List.ofFn (res (row i))) + 1009 * pack beta (List.ofFn (q i)) := by
  decide +kernel
theorem norm (i : Fin 6) (k : Fin 34) :
    (∑ j : Fin 24, (u (row i) j : ZMod 1009) * (am j k : ZMod 1009)) = (res (row i) k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => u (row i)) am (fun i => res (row i)) q aw aw_read
    (by
      intro i k
      calc
        _ ≤ ∑ _j : Fin 24, 1023*1023 := by
          apply Finset.sum_le_sum
          intro j _
          exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (am_bound j k)
        _ < beta := by decide +kernel)
    (fun i => res_bound (row i))
    (by
      intro i k
      have hq : q i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_bound (row i) k
      change _ < 67108864
      omega)
    checks i k
theorem arm_part : ∀ (i : Fin 6) (k : Fin 34),
    M11R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M11Norm.T0

namespace RectangularH3.BandCoordinate1522.M11Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M11Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xf15128d0f8e0c841165149a0e1b14151110099d102211a30f690d210a160c1f0d120b2e10820c730dfa12340ddc0c9f0f7211860af30df30d2b0c6410f811300f690b7a,0x10210bef10b509760fb90eab0b2a0eb512a3108911660fdf0e020d5909270af50c2f06df0fcc0ab40d5e130a0d090afe0d6a0fb70b8909a30a8a0da50c820f530d320958,0xe1f11d00ecd0b7a10e413600db313170f9f0b2b0f220ff10e3d0c840b4c10270c2a0afb0f9d0c970b120f900a570cee0c2c102f0b920ed410100cdd119e101b0dd50b06,0x143e135312680bf816a116111161141f124c106614950f470ffd0eac0d1a0f960f500a5811340d870f1612d30dc9121e10f4122a0ede13050fc512d8120b10b813700957,0x1273103f0e870c8612ca11730d95117b10d40d1112480eb40d1f0c390a190bb30cba0c4010360bb00daa11bc0c581018103711d10ef00db80dfd0f8f0f6e0e500f9f080f,0x1219121a117a0d0f13d2139d0e1e12060df10cf20f2f0cfa11ce0e2a0b0e0fc70d7606bb0f700d041017138b0e150d7a0f3910140d660cd50d250cf10f960f6d12020a7c]
def q (i : Fin 6) (k : Fin 34) := (qd[i.val]! >>> (16*k.val)) % 65536
private theorem checks : ∀ (i : Fin 6), (∑ j : Fin 24, u (row i) j * aw j) =
    pack beta (List.ofFn (res (row i))) + 1009 * pack beta (List.ofFn (q i)) := by
  decide +kernel
theorem norm (i : Fin 6) (k : Fin 34) :
    (∑ j : Fin 24, (u (row i) j : ZMod 1009) * (am j k : ZMod 1009)) = (res (row i) k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => u (row i)) am (fun i => res (row i)) q aw aw_read
    (by
      intro i k
      calc
        _ ≤ ∑ _j : Fin 24, 1023*1023 := by
          apply Finset.sum_le_sum
          intro j _
          exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (am_bound j k)
        _ < beta := by decide +kernel)
    (fun i => res_bound (row i))
    (by
      intro i k
      have hq : q i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_bound (row i) k
      change _ < 67108864
      omega)
    checks i k
theorem arm_part : ∀ (i : Fin 6) (k : Fin 34),
    M11R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M11Norm.T6

namespace RectangularH3.BandCoordinate1522.M11Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M11Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x34e00000000000002bf000000000000000002c30000000000000000000000000000000000000000000000fb000000000000000000000000000000000000000000000000,0x11c60f0d0f8f0a5e11af15460e9312d7122f0d3b127b0ec2109b0f070b8a110c0f020c3a137d0ec90f87131e0d4412fb0fc910c40e7a11041377134d11400eca10be0a05,0xf7a0ef10ec108701053125c0c8a1043127d0e1a111f0e240c550c0407fd0b530c7d09d80ec50a3f0c4910ab0b720d1e0cf10d8609f40b5f0b110f040c280db40d690858,0xfd40f2811750b510d790f700ca30ff2112e0a520deb104a10fc0e210aaa0efa0ccf0a8310b10df80dd5118d0de10e0b10e8137c0dd20eaf0f7c0ebf0f590df60f3a097c,0x110510050f250b3010ac0f480ae30d7a0e110c900d0f0d160e9e0a1a09840b1b0aaf060e0b85089d0c080ed90b17092b0b0f0f760aea0bec0ab009af0c860e1c0c77094c,0xe350c0010ed0a97112712710f541340110a0b5b125e10c70eb90ec0098d0b440acc06e50ffa0bcf0c6e10120e710c9c0e5011670c6f0c5e0d520f7c100910280d230a6e]
def q (i : Fin 6) (k : Fin 34) := (qd[i.val]! >>> (16*k.val)) % 65536
private theorem checks : ∀ (i : Fin 6), (∑ j : Fin 24, u (row i) j * aw j) =
    pack beta (List.ofFn (res (row i))) + 1009 * pack beta (List.ofFn (q i)) := by
  decide +kernel
theorem norm (i : Fin 6) (k : Fin 34) :
    (∑ j : Fin 24, (u (row i) j : ZMod 1009) * (am j k : ZMod 1009)) = (res (row i) k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => u (row i)) am (fun i => res (row i)) q aw aw_read
    (by
      intro i k
      calc
        _ ≤ ∑ _j : Fin 24, 1023*1023 := by
          apply Finset.sum_le_sum
          intro j _
          exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (am_bound j k)
        _ < beta := by decide +kernel)
    (fun i => res_bound (row i))
    (by
      intro i k
      have hq : q i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_bound (row i) k
      change _ < 67108864
      omega)
    checks i k
theorem arm_part : ∀ (i : Fin 6) (k : Fin 34),
    M11R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M11Norm.T12

namespace RectangularH3.BandCoordinate1522.M11Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M11Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0x8bf0bb90c9809730cfd0c7d0a0e0bfd09fc0a100b4609e20c5d095209190a9309e9070f0b5c06b2090d0b6c0a10076308200b4809410939075f08360aee0cd50b530853,0x148412b813370ed715d0145410f315e114801115145b148b1130106e0c8d0f7f0dbc0c5b13a60eed0f0e15210f720f73115814940f220d3b0e300e6913c7134e11090c6d,0xe690f3a0e9c0b870f2313880d70123c0ea207110e1a0f720ea30d1d08720bfa095609a60f800bbd0cee10590d160c2f0d6511480cb909e80c160aba0cff0fab0a4b0975,0x700067002f00300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2280225015501f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
def q (i : Fin 6) (k : Fin 34) := (qd[i.val]! >>> (16*k.val)) % 65536
private theorem checks : ∀ (i : Fin 6), (∑ j : Fin 24, u (row i) j * aw j) =
    pack beta (List.ofFn (res (row i))) + 1009 * pack beta (List.ofFn (q i)) := by
  decide +kernel
theorem norm (i : Fin 6) (k : Fin 34) :
    (∑ j : Fin 24, (u (row i) j : ZMod 1009) * (am j k : ZMod 1009)) = (res (row i) k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => u (row i)) am (fun i => res (row i)) q aw aw_read
    (by
      intro i k
      calc
        _ ≤ ∑ _j : Fin 24, 1023*1023 := by
          apply Finset.sum_le_sum
          intro j _
          exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (am_bound j k)
        _ < beta := by decide +kernel)
    (fun i => res_bound (row i))
    (by
      intro i k
      have hq : q i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_bound (row i) k
      change _ < 67108864
      omega)
    checks i k
theorem arm_part : ∀ (i : Fin 6) (k : Fin 34),
    M11R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M11Norm.T18

namespace RectangularH3.BandCoordinate1522.M11Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 11 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M11R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M11R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M11R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M11R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M11R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M11R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M11R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M11R18.exact_arm q k

theorem norm_all (i : Fin 24) (k : Fin 34) :
    (∑ j : Fin 24, (u i j : ZMod 1009) * (am j k : ZMod 1009)) = (res i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val,h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    simpa only [he] using T0.norm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    simpa only [he] using T6.norm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    simpa only [he] using T12.norm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    simpa only [he] using T18.norm q k

#print axioms exact_all
#print axioms norm_all
end RectangularH3.BandCoordinate1522.M11Norm


namespace RectangularH3.BandCoordinate1522.M11Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 6)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 6) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 6) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 6) (ce (.inr i)) j : ZMod 1009) = _
  rw [free_nat, Matrix.one_apply]
  split <;> rfl

theorem typed_normalized1522 (i : Fin 24) (j : Fin 24 ⊕ Fin 10) :
    (leftMat * actualMat) i (ce j) =
      j.elim (fun q => (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) i q)
        (fun f => -hMark (ce (.inl i)) f) := by
  change (∑ k, (u i k : ZMod 1009) * (am k (ce j) : ZMod 1009)) = _
  rw [norm_all]
  cases j with
  | inl q =>
      rw [pivot_nat, Sum.elim_inl, Matrix.one_apply]
      split <;> rfl
  | inr q =>
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 6) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M11Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M11Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark11_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 11) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 11 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark11_arm_containment1552
end RectangularH3.BandCoordinate1522
