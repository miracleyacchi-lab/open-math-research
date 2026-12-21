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
namespace M13R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0xb1d3ba6cf6c034e3695be1dffccf92bd7758318f5b3628b37b6bee553503ba72a8d36bdd9861a08bb938c,0x28f72d81b2b8f15c0c0a32b86814d8a2d55da0a988b278aac37a98de0d5c958d6b55926ad45bfb53b1f0b,0x2f91eda0cdf5e93c9959073d27d75635c6997815682f42d13f0a3894394ccf1d481b2cb144999db3c1a2f,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe858fca806,0x33bc3b4b7a80000000,0x21fd3bb800000000000000000]
private def quoData : Array Nat := #[0x53503db04d303010546011b04d305e4055603f1039d063d06be051e05e1054f051603cc070d054d075507a006b80764063f053f058804c4009c06ce07f704e7068905bb,0x2230209042102d1046004160262016f043b04bd03e0052301fe05a703d705710277040303390486021301d3039804310486031204c203ea04b3049f0494022c01ee0464,0x328046a01e602dd036e031c054603de04f9023a062c05f20364035f022e02e4050b037d0168051f02bd0644044904da01e901b30600049a040004c0019c01d4027a0449,0x100000001,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 13 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 13 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 13 (row i)) nn res quo word words_read
    (fun i => raw_fit 13 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M13R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M13R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0x2ca05423d30000000000000000000000000,0x21f0ebb80100000000000000000000000000000000000,0x4234b7a9d0000000000000000000000000000000000000000000000,0x2ca05423b90000000000000000000000000000000000000000000000000000000,0x8173bd2fd300000000000000000000000000000000000000000000000000000000000000000,0x8173bd2c01000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 13 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 13 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 13 (row i)) nn res quo word words_read
    (fun i => raw_fit 13 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M13R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M13R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x2a69473045cd6de0530eba3f0c8f7be5eccb809599efc331872ac16d6295379f459272bb4e15d58b2ec57,0xac2fc56cc84ca1e630ca08cf1312f61ea2ae8e223326df9b0f0827713f96aaabcc834b77c56c07a737403,0x7798e81e17290df0388454506dc60a70f59abee298caf7b7d6c976d2b1632ee221078798126788a47bb28,0x59f2a62511c1c3c042c46620f69acaaf8bec465a94c929bb448f6398306cb67ab92890835fdd64abd2b2b,0xd6c000000067c000000000000003e700000000000000000000000000000000000001cc0000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b4ae42b30e693d9554bec56c54974ae1b1b2ca36edd94]
private def quoData : Array Nat := #[0x2f01da0158008d0139013f02b60145016800bd02ce0291015b022600d700f702d900eb0023034d008a030e02a201c7005a01a5029e01840037019b00e00157022a02b5,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x74002f0039009c00be004a00060017006200b6002c0066008e00a000a400cb007700940048002d000900bf008c00520034008600ca00ba00d0009900600004002f0064,0x1000000000000000200000002000000000001000100000000000200010001000200010002000100000001000100000000000000020000000000010002000000010002,0x0,0x10000000000000000000000000000000000000000000000000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 13 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 13 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 13 (row i)) nn res quo word words_read
    (fun i => raw_fit 13 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M13R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M13R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x35b000000019f00000000000000000000000000000000000000000000000000001cc000000021900000,0x7d90f0af44e954bd32cc660d0c78ee475d58e1dd4ec54bec67075b189fd55250b4859f0d3213ea6ecc700,0xa30a114d815f9e0e3cfb94d3c05dc65c81bef68d1242844bf3d3a3a1e07706b8f535023573c2c318ef77,0xd79e4ccba0c16da96235c65611737c847c06890e48c1397104aeb3db6853ea755b54ab575ea9cf378311e,0xd6c000000067c0000000003d50000000000000000000000000001fc000000000000000000000000000000,0x44f7807817489afd4c501c1a413068071eaab44e47fc42d38bd7ae5bf1195a816d14492d231693521c6a7]
private def quoData : Array Nat := #[0x0,0x24d02a601440229020002660279022803bc019c040703f1020d019f01bc026f026b029401290298025a02f00232039001cc007204070317036803b2014e0060009901f2,0x2d009a005c00a5004a0073009f00c50084009b00000075006400d400120046004c0010009b00c0002f0014002e0075005400c6002f0034003d001400b20071006100a4,0x100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x38e010200ff015e03f700da035702dc0201028a00d401df0085033d00be014c011f029a02d3018f00d0021f00cf00f702f600c30028022703a7008c0145038a015a02d6]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 13 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 13 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 13 (row i)) nn res quo word words_read
    (fun i => raw_fit 13 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M13R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M13Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0xb1c00013b0000a6c0000f60000c0000034e000036800015b0000e1c0001ff0000ccc0003920000bd4000375000083000018f00005b000036200008b000037b00006bc0002e500005340001030000ba400032a00008d000036b0000dd800018600001a000008b0000b9000038c,0x28c0003720000d800001b20000b8c0003150000c0c00000a000032800038600008140000d80000a2c0001550000da00000a9000088800032700008a80002c300007a800018d0000e0c00015c00009580000d60000b5400019200006ac0001450000bf80003530000b1c00030b,0x2f800011e0000da00000cd0000f5c0002930000c9800015900000700003d200007d4000356000035c000069000097800001500006800002f400002d000013f00000a0000389000043800014c0000cf00001d4000081800032c0000b14000049000099c0001b30000c1800022f,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e8400018f0000ca8000006,0x33b0000c3800034b00007a80000000000000000000,0x21c0003d30000bb8000000000000000000000000000000000000000000000,0x2c800020500004200003d300000000000000000000000000000000000000000000000000000000000000000,0x21c00030e0000bb80000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x42000034b00007a80001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2c800020500004200003b900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x81400033b0000d2c0003d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x81400033b0000d2c000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2a400029400007300000450000cd40002de000005000030e0000ba00003f00000c8c00037b0000e5c0002cc0000b80000095000099c0002fc000033000018700002ac0000160000d6000029500003780001f400005900002720000bb40000e100005d400018b00002ec000057,0xac00002fc000056c0000c800004c800021e00006300000ca000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0003960000aa80002bc0000c8000034b000077c0000560000c040003a70000374000003,0x77800018e000081c00021700002900000df000003800008400005440001060000dc400020a000070c0003590000abc0002e2000098c0000af00007b40003d60000c9400036d00002b000016300002ec0002220000104000387000098000012600007880000a400007b8000328,0x59c00032a00006240001110000c1c00003c00000400002c4000066000020f00006980002ca0000af80000be0000c4400025a000094c00009200009b800034400008f4000239000083000006c0000b640003ab000092800009000008340001fd0000d640000ab0000d2800032b,0xd6c0000000000000000000000067c0000000000000000000000000000000000000000003e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc00000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b480002e400002b000030e00006900003d900005540000be0000c540002c5000049400034a0000e1800031b00002c80002360000edc000194,0x35b0000000000000000000000019f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc000000000000000000000002190000000000000,0x7d800010f00000ac0003440000e9400014b0000d300002cc00006600000d00000c780000ee00004740001d500008e00001dd00004ec0000540000bec00006700000740001b1000089c0003d5000052400010b000048400019f00000d000032100003e800026e0000cc4000300,0xa000030a00001140000d8000015c00039e00000e00003cf0000b940000d30000c040001dc000065c0000810000bec0003680000d1000024200008440000bf00003d00003a30000a1c00020700007040002b80000f5000035000002340001730000c2c00003100008ec000377,0xd780001e40000cc80003a00000c140002da00009600002350000c64000161000017000037c00008440003c0000068800010e000048c00001300009700001040000ae800033d0000b680000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0xd6c0000000000000000000000067c000000000000000000000000000003d50000000000000000000000000000000000000000000000000000000000000000000000000001fc000000000000000000000000000000000000000000000000000000000000000000000000000000,0x44c000378000007800001700004880001af0000d4c00005000001c00001a4000013000006800000700001ea0000ab400004e000047c0003c400002d000038b0000d780002e50000bf000011900005a80000160000d1400004900002d0000231000069000035200001c40002a7]
def rd : Array Nat := #[0x63e0792c00b4417a3400da0397d400c740000000000000000000000000000000000000000000000000001,0x6aa2e620002e7b9a9c00688d360c00f080000000000000000000000000000000000000000000000000400,0x5ca0a9400030038480009236543c0094c0000000000000000000000000000000000000000000000100000,0x1d92d5cc00af75f6280030cca23800c1c0000000000000000000000000000000000000000000040000000,0x35ed2d64000d8ed89c0027ce00c400f600000000000000000000000000000000000000000010000000000,0x83044e34002d9d448000ae48dd6c000300000000000000000000000000000000000000004000000000000,0x95e36584007553b31c00dc2866d000c480000000000000000000000000000000000001000000000000000,0xbd84b99c00f36816b400255e97bc00bac0000000000000000000000000000000000400000000000000000,0x7d3d57d4008a5fe8840051c721ec00c240000000000000000000000000000000100000000000000000000,0xec5da0e8006cd6cf74005baa0f440062c0000000000000000000000000000040000000000000000000000,0xa6c63f84006ca57494007318023c00d3c0000000000000000000000000010000000000000000000000000,0xa143f2dc00614c4ab8009400942c00b980000000000000000000000004000000000000000000000000000,0xcd8000000089c0000000003e9000000000000000000000000000001000000000000000000000000000000,0xe84b8108006e42534c00ae10052c004580000000000000000000400000000000000000000000000000000,0xd68abbb0006cfacb6c00095b28a4005b40000000000000000100000000000000000000000000000000000,0x7eccc2c0002c5b1300002293d8c400d040000000000000040000000000000000000000000000000000000,0x1c043ebc0048f94f5c0025d485cc005bc0000000000010000000000000000000000000000000000000000,0x9c36589800265e817c00317ef414003280000000004000000000000000000000000000000000000000000,0x3e81b46400b58dff3400dcd0928800cb80000001000000000000000000000000000000000000000000000,0x779552cc0040763434008fd447cc006440000400000000000000000000000000000000000000000000000,0xca79c1580074b2c920003ecd63b000d900100000000000000000000000000000000000000000000000000,0x2c4e1b30010000000000000000000000000000000000000000000000000000000,0x692eadc00100000000000000000000000000000000000000000000000000000000000000000,0x8173bd2c01000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x487b1ec50e012938e0d26c979f16709e8987ff564c68bece7c92e6ebe771,0x848128655061082a93dad1da4b47270f4ed4f53c37ceb9060f11bceab595,0xa17756bec05ecec2b14c7b93b5b51bb5e3c3603a425866c1afefe594f58c,0x9cc4fd39546c4a219848f567e6c63c19b9d951918d1925d973a89583ecea,0x2f02a4dd678d6168192b6089f19fb33782adbb8bd9b5edd0ba79635b79a2,0x603ae647039f782efd5a4fe301435033705bd38fbab11593cb74a5e01f3,0x42e59f8c26de4a144740fbc3c89896a6c9de2bcc90f1bc8fe381e83ab68c,0x350a1df973e480ac473c069b86d2eb203c27889ec3245b562d76544b8043,0x2d3689f94ea546c1a3818941f2867b888a85acdc99e8b9f1fbafe5a52c9f,0xa43d51b3a000a11b0d346a88d1439c30f5b87844800387233e1ae4059630,0x34fbc6567e3c122c98ea7cb11de4526eb12c87aa18555f237bd1a639adb,0x286c061fa999ea830946c3154d54fa27c689af87c8795c174c2a73bbdce7,0x2d10000000000000000000000000000000000000000000000000000000,0x8b7575412408e0dec36c41354f4548de9505175a4c32e349f393cabbe7ed,0x9c3c3d9dbacae696c174d755eb3bb6b46f4374baba2cae02b850496c39bf,0x58679e61202cb3e8929c58aef2776e11ed2319fc17afaf422524bc163a1c,0x2e07745048e16b042b7e491917828f93e18af6980c59b9fe727285385a15,0xd204d63ddc428c47427d8272c17abd264da8548be126f245b2fac978b5d0,0x53301e8a8d6e39c1b7470b8e3af613d42a1170918f452fa14d995e00bfe8,0xf207c010cb9c56781c9510b04cea6b0f84fd442a19217df8f42278076138,0x9039b2d172bf55c9b61896cfbaf8af1eb9b07161a752d4c1e41c2fd74c39,0x480000000000000000000000,0x27f0000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M13Norm

namespace RectangularH3.BandCoordinate1522.M13Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M13Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0x10d6165f13580b47123f11d50bbc0c880dda12990d771578100e136e13780c840d9510480f2910da0c34169b0f6b0c8f1352151d1265138e11390c05114d108c107b0d26,0xb6112f612080a69127410050e3f0d470b610fe60ea8129e0dfc11d812f80b270df410c10df011170aed13260ee90c6e118212631182122a10eb0e4810aa0f1810b40f2e,0xc14122a0eae08de0e830e730ba70e360b830e2d0ae80fc40be20d110f420a2a0c2f0bfa0bde0bcc0a7d13830ddf09a90eab0eb50dc40d9f0ab70a6f0f390b710e170c4b,0xa5410c20c8e0a440fec0ef70c1f101d0c6e0cdf0be512840d7d0f6911350b5a0c8f0bc80e330de80c4a11b50eaf0a420f02103e0df90cd40bd50af70fef0c7f0e320cd0,0x7e1108b0d7008e80e860d5e09770b8f0ba70e340d5010fc0dd90ecb0f7809cf0c450eaf0c2f0b16089d0f2c0e630c2d0d5c0f4b0d660dc50bcd09d60c160bce0df80b82,0x92e0fd110a60b200dc70e800bf50c5a0b6a0a8e0af30f150d3e11c90dd40a270b980a6f0e000c9a0c5b10a50cd607f80d8a0d5b09c30cd60ae20aec0d960ba50e540c7a]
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
    M13R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M13Norm.T0

namespace RectangularH3.BandCoordinate1522.M13Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M13Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xf1b122213110c52131e0dd40e360cea0c80107f0c8614230e5413c312290bac0bbe0cb4100b0dc60b00140c0f0f0c94121d12ae106a0f5c0ec40f9610e60e8c11520e2c,0xae8101f0fac0cc110ec10680fa90fc10c300c800d2e10000ce810ec0ee40a590cd40dc40e650bd009e611800f1b0d1e0ec80ffb0e270f510cd60e030e150e500f050ba6,0xac30deb0ef908a40e960b110a4c0c150a600e3709cc0eb90b3d0e180ce207d20a2e09f50b40081507b90f6b0ce40a0d0c9e0da20ba20ade09ac0ab80cce09f20c68095e,0xa2b11410b3f06180f30107d0a6f0e4e0b0210390cbd0eb50b5f0a6e0d6c08ae0c70101409750c7c088110870c84082b0c450dc80e0210ce0e450bc30c7b0a050c360c87,0xa930d5a0db40af310f10e4d0b8710260d890bf40c6710bf0dbd0eda0e1b09f90bb00ac90dc50a3e08e90f8f0d7809010eb40fbb0bf80d410bf50c100d8f0a2a0f5b0c2f,0xbc612a80d72098210070f760b510c8c0a3a101b0db811460c2d0e7f13520cda0cf30efb10380d4508e814570dac0ef00f971186118112a60d9d0c5a11690dc10f750eb5]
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
    M13R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M13Norm.T6

namespace RectangularH3.BandCoordinate1522.M13Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M13Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x2650000000000000128000000000000000002bc00000000000000000000000000000000000000000000016b000000000000000000000000000000000000000000000000,0x109c172514370acb0f3210340c280b360c9a0f1d0dfd11c80ef9157d12890df00dd710d80e91130d0d3f17280df60d1f10e210de0eae13ca109f0d7a0f430f34100c0e3c,0x1103180711580c63153013360f18115c0e3f125c0efb129a0fbb11eb14020c680eb810dd11c310d40cdd157c12440f8111a41444134512180fb60f7f11e5118110d70f99,0xc8a117d10c30a3e124511bc0d2d0ded0c0010630d9511640d9111da0fdf09d90c820d880aaa0e250b3f13f40df90b8a0f7d12560f6c12080fd00c330dca0d920e940d43,0x9d010020e4308de0d890ceb0b330b7e0a310b070bdd0e8c0b96110e0e0b0974096c096c0ada0abf07a00c9f0b760b130b260d040ae80e0f0b120bd70b2a0bc30bea0a34,0x93412ba0f390a330d3c0db20a8c0d2c0dc00d080d8311970ee9115f109c0b810ea70f860de20f460dea133310730ab10e8f0e860cab0eba0d0b0cc50f830c5a0f140de0]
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
    M13R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M13Norm.T12

namespace RectangularH3.BandCoordinate1522.M13Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M13Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0xeda1322117e09920fe1124f0c980ecb0d5f0d680bae11680c3a121f0efc0a180b100d770e0e0b96090a125f0c8809f70f831274102e10900bf60adc0d380d5f0d310b60,0x9d810b80ba108530e0d0d850c5b091708750e640dc5106b09aa0cad105509090b5b0f9e0b6e0f8609a811e80c510df80d570eb90f6510ba0d220a3b0cc90e8a0cec0d38,0xba60fb70b8308ab10460ddc0e970ce807040d540a8c0b8108df0bac0ea009800a9d0dae0cd20c7407bf11780af00b270d150c770d100e470b640bc40d050cdd0d680c3e,0x30009000400110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x147020b0215026c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M13R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M13Norm.T18

namespace RectangularH3.BandCoordinate1522.M13Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 13 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M13R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M13R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M13R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M13R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M13R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M13R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M13R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M13R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M13Norm


namespace RectangularH3.BandCoordinate1522.M13Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 8)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 8) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 8) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 8) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 8) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M13Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M13Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark13_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 13) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 13 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark13_arm_containment1552
end RectangularH3.BandCoordinate1522
