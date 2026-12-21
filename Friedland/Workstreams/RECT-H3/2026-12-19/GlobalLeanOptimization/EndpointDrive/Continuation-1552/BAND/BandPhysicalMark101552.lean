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
namespace M10R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0xe667d258c25af724f3056917a3adc0073517a3cbabd5857e001ae20c864d445b7c94fb11dc4ce6b32552a,0xa6f1cb2a7704c8ba96f1185f5d34f9904ffc31a4a90d74cc1c9736d0d09ec14500daa5ee034bba53b0e3c,0x9bc42d5333a5d8c3fda3b2a80696c642b65487ec5d5bd4d2641b0c5a0b0825d53179bba179713d1748afd,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe84c2e8eca,0x26ee1d472f40000000,0x2aeb3f0800000000000000000]
private def quoData : Array Nat := #[0x30b020d0313031c02bc00940284028a032a01cb022a027c0461024802f902b202490129039f017b03a3049d0368044a036903260272029e0046038d049d02c8046801c3,0xc200d9014a014c01610147012a00cf016e019d00d2018100cb01d000f9017400b00102013c017f008f00740103012b012c016e0115010c016c0121018e00fc00f0019b,0x10f02aa01a8011b021f01cc03d102350262014e03dd03ac01ee02f5013b018603c101bd009e043601140445035402a800f501e1039a0279013b0267013301e702920393,0x100000000,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 10 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 10 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 10 (row i)) nn res quo word words_read
    (fun i => raw_fit 10 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M10R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M10R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0x1ebf02aeb30000000000000000000000000,0x2af87f080100000000000000000000000000000000000,0x2ad472f467000000000000000000000000000000000000000000000,0x1ebf02acae0000000000000000000000000000000000000000000000000000000,0xfc26e51eb300000000000000000000000000000000000000000000000000000000000000000,0xfc26e51c01000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 10 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 10 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 10 (row i)) nn res quo word words_read
    (fun i => raw_fit 10 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M10R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M10R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x9c3ee64245419dcf20c91eeb78b4004a6e2d30a69239a387c461e94650eff825d024d4d495f6365e247ae,0xac2fc56cc84ca1e630eb08cf1312f61ea2ae8e223326df9b0f0827713df6aa976c834b77c56c07a737403,0x778afb2c913a1f61c143b68b51c6b39f62a85a1a5940e4b177f88d6de481bcf9443ea6dd00959e2a71b20,0x30111783786232589da26b5acc47ebd296b07cadfb06d1a716db5e7a01b8ee0ee9df9b3a6b3dc4185bb7d,0xf40000000700000000000000002cc000000000000000000000000000000000000000b0000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b49fb2b30e693d9554bec56c54974a7171b2ca36ce994]
private def quoData : Array Nat := #[0x1f4024002cc02c10208011302ea020802d9013802ea02a803b9024402350202029c00d301f3022c026804b0036a03d1024c02f2028b0286003602ed03320294041a01f2,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x23a0277039f02f205b0020e00280246039c05f6012704b1038a03f303cc04d60464039e03bc024b028f043304a703c201220328064e04e703f6053c04ba0068029003ff,0x16800d50067004702df000f021700ba006b0194017800bb00b8024500d201a802af013002b701e50096019f0193001c00bf00f702ad0025008a018f027b002d01e7025b,0x0,0x10000000000000000000000000000000000000000000000000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 10 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 10 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 10 (row i)) nn res quo word words_read
    (fun i => raw_fit 10 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M10R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M10R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x3d00000001c0000000000000000000000000000000000000000000000000000000b000000019c00000,0x553cb4a9071733ba01af0c3633f6d22f6e0bed0159cc73bc2025f4d19ae643a004082e7aefc919abf0e90,0x8fd96577bad53e646cd97a6664b7a0db131ccd50b8fbcaebac37cc5c4e98e51df4063345d53a6f4646135,0xd79e4ccba0c16da96235c6561def7c3dbc06890e48c1397104aeb3d4e853ea755b54ab575ea9cf378311e,0xf4000000070000000000030300000000000000000000000000005c000000000000000000000000000000,0x916585f0a05a23682fb650f502f540c5d87100459db036e138cffcf2f6d7c25297f2a49e1108aacc7e544]
private def quoData : Array Nat := #[0x0,0x40603b10454021e03be0434048d048c063f038f0675081203f805e105a00627039d0587042a072405ff04c0055507b5077603010626057303fd06ee053303d10260059d,0xcd02c801a602f60153021402db038d026202c90002021b01cb03cd00540144015b004a02ca037100d8006000d30219017e038f00db00f20117005d0335020501be02f4,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x4250118033e03a6056e026c04ed01da03d0042c0173033e01730383021602c300aa034d03b20254010101490249013502cf0355004a028c0566021202d404e003d504ea]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 10 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 10 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 10 (row i)) nn res quo word words_read
    (fun i => raw_fit 10 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M10R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M10Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0xe6400027d00002580000c200005ac00037200004f0000305000069000017a00003ac0001c0000007000035100007a00003cb0000abc000158000057c00020000001ac0002200000c8400024d00004440001b70000c940000fb000011c0001c40000ce40002b3000025400012a,0xa6c00031c0000b28000277000004c00008b0000a940002f100001840001f50000d340000f900009040000ff0000c300001a40000a900000d700004cc00001c000097000036d00000d000009e0000c1400005000000d80002a50000ee00000340000bb80002530000b0c00023c,0x9bc0000420000d500003330000a5c00018c00003fc0001a30000b2800028000006940002c6000042800036500004840003ec00005d40001bd00004d000026400001b00000c50000a08000308000025c00015300001780001bb0000a14000397000013c00011700004880002fd,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e840000c20000e8c0002ca,0x26e0000e1c00014700002f40000000000000000000,0x2ac0002b30000f08000000000000000000000000000000000000000000000,0x1e80003f000002ac0002b300000000000000000000000000000000000000000000000000000000000000000,0x2ac0003870000f080000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2ac00014700002f4000067000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1e80003f000002ac0000ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xfc000026e000051c0002b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xfc000026e000051c000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9c00003ee000064000024500004180001dc0000f200000c900001ec0002b700008b400000000004a40002e20000d300000a6000092000039a00003840003c4000061c00029400006500000ef0000f8000025d00000240000d40000d4800015f000063400025e00002440003ae,0xac00002fc000056c0000c800004c800021e00006300000eb000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0001f60000aa80001760000c8000034b000077c0000560000c040003a70000374000003,0x7780000af0000b2c00009100003a00001f600001c00001430000b680000b500001c40002b300009f400022a000085800021a000059400000e00004b00001770000f880000d60000de40000810000bcc000394000043c0002a60000dd0000009000059c00022a0000718000320,0x30000011100007800003780000620000325000089c0001a200006b40001ac0000c440003eb0000d2800016b000007c0000ad0000fb000006d00001a40003160000db40001e70000a000001b80000ee00000ee00009dc00039b00003a40002b30000dc400001800005b800037d,0xf4000000000000000000000007000000000000000000000000000000000000000000002cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b480001fb00002b000030e00006900003d900005540000be0000c540002c5000049400034a000071400031b00002c80002360000ce8000194,0x3d000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000019c0000000000000,0x5500003cb00004a8000107000017000033b0000a000001af00000c000036300003f40002d200002f40002e00000bec000101000059c0000c700003bc000020000025c00034d00001980002e60000438000200000040800002e00007ac0002fc00009180001ab0000f0c000290,0x8fc00019600005740003ba0000d500003e6000046c0000d900007a400026600004b40003a00000db00001310000ccc0001500000b8c0003bc0000ae80003ac000037c0000c50000c4c0002980000e500001df0000404000233000045c0001530000a6c0003460000460000135,0xd780001e40000cc80003a00000c140002da00009600002350000c640001610000dec00037c00003d80003c0000068800010e000048c00001300009700001040000ae800033d00004e80000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0xf4000000000000000000000007000000000000000000000000000000030300000000000000000000000000000000000000000000000000000000000000000000000000005c000000000000000000000000000000000000000000000000000000000000000000000000000000,0x91400025800005f00000a000005a0000236000082c0003b6000050c00035000002f40001400000c5c000187000010000004500009d800030300006e00001380000cfc0003cf00002f40002d70000c2400012900007f00002a400009e000011000008a80002cc00007e4000144]
def rd : Array Nat := #[0x9b46ce9c00a8a37ccc0064a95f2800b940000000000000000000000000000000000000000000000000001,0xe0e3abd400cb7bcf20000a6a075800fb80000000000000000000000000000000000000000000000000400,0x5b221a9000506fee040019098a98008740000000000000000000000000000000000000000000000100000,0x6a856e78009142fb5400074d829c007780000000000000000000000000000000000000000000040000000,0x270ef9840044788cd8002bd055c8001380000000000000000000000000000000000000000010000000000,0xe250cfa400475bed88005b75c334000940000000000000000000000000000000000000004000000000000,0xa9030cdc007131bc840076beb1a8004700000000000000000000000000000000000001000000000000000,0x96b0e73c002055658400ccb3653400e5c0000000000000000000000000000000000400000000000000000,0x59ead78800c7d488280023d8097c005480000000000000000000000000000000100000000000000000000,0x10a0feb4005843173000df24add0005900000000000000000000000000000040000000000000000000000,0xef84a5480040f0d068006ac6e2f4003000000000000000000000000000010000000000000000000000000,0x1cba268400ade37b1c00504b3f30003780000000000000000000000004000000000000000000000000000,0x8c00000000f28000000000329000000000000000000000000000001000000000000000000000000000000,0x8f230928000c21a7d800ea03b0a0004400000000000000000000400000000000000000000000000000000,0x5d0c264400c81933ec0087c22858009e80000000000000000100000000000000000000000000000000000,0x15dce4680041025d540027debb1c00a5c0000000000000040000000000000000000000000000000000000,0x2ac91420007e2e53e40055796c84001400000000000010000000000000000000000000000000000000000,0xbf7901b400530010cc002ee796e4001d00000000004000000000000000000000000000000000000000000,0x59f7140800ebecaee0001f03a89400b180000001000000000000000000000000000000000000000000000,0xeccd25580015d03cbc009db6ac5c008bc0000400000000000000000000000000000000000000000000000,0x5b37ef50009f6fc04c001226183c002d80100000000000000000000000000000000000000000000000000,0x7ffd4e6c010000000000000000000000000000000000000000000000000000000,0x92c90c080100000000000000000000000000000000000000000000000000000000000000000,0xfc26e51c01000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x76e718ac9682a5dfbd2a398087a09863367e3ba23eb0e494971a455597a4,0xc7db6bb76803c3f4d447c5f3fb1396748f98311c6dd355e77e444cb49c15,0x8ac832435fec00a80cea9aae6d1249e0c0b36658a091f90a3ec83d7c22d3,0xbcbbdb5d81ee94206e5cdf9c93110fec5dca707771f8549d86d68a8340b1,0xc577d3314c80e5ab92a19cacf8d8037f12d89b359f8367829f7b590633ed,0x9146803df3bfa38b727b16c4ded900f3f0aed881ba5096b0a8e240a06c75,0x4dbc4d337296332833636ad71f428e1525564f3ae2215a0439bf4f04826e,0xdeae2ef1ac2ff980a148da43a8905c66ef515edf7459a887c608efc19de9,0x40a2602c6e9484c27ceb782ab2788c0769ee964263e36e3239d68f390c08,0x9dada1d94ed919683742541ccfb7953709617d41c7e8631b3c983419e558,0x2c2c9cab64f62c2699d5d0cab2ed3f3107d23d7eb1cfe7b4bbab5a8f2da3,0xd372c4d79d96f118cad05f67a4bc42ab86b80abc3a5c72115ed52a2e5e63,0x1540000000000000000000000000000000000000000000000000000000,0x9ff6814b6b2336035528ef21511d5634fb1ba18b563857a1cca8a3e61e81,0xeff63cf7412116e40df6c251af2d72b14b3a230329cc3311b41d1fcd0d72,0xd76f7c79e91a58ecbb0339b1726089a5f1df2a85a7ddc70cfbc8c7006ae7,0xc97103311d31ef6b39b568ba75f4374337985d2f59114ec5bf6677d898e8,0x4096de8d3eb215bba33c78d1a838df3bb7d0718c0e20dab44ed7f8458eb6,0xa3d256f14e771d3b20453bfa89d6ad193a31e3169ec053397ead4dc1ac29,0x54eb576330d1b2c152a975eaacd6c58d0922aa2e73f4f56c8e3e146a9360,0xd019277066846dc0b6cac53eda2007d456eecceacc07e1bf7dcba55e7147,0x740000000000000000000000,0x1a60000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M10Norm

namespace RectangularH3.BandCoordinate1522.M10Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M10Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0xdfe0f2c093209cc0bdb0e910a9f0d25078e0d9e092a0b5008090cef09580a100b5f08cb08af09b50813121d08060a540cfa0a980a850a5908d809a80ba20d410a370814,0x106a0fd80e580f0e0cf3105c0cf30c420b800f8e0bf010c80ece0ea70d9609430f2d0de00d380fc10eca11050cbd0aaf16120ec70b9c111f11400a2a10060ff70ace0e18,0x1611173512fd123a0cd613ef0f6a111c0e3212350d6d164e11821565137a116f141910c3107a11aa0eca164411171070175a11f40de8133113ba0f4e14f012ef113b1358,0xea510470dac0ca40bf410740cb10e040afb11a70a47117d0d580ffc0b20082f0de708e10a9e098e0d9f13cb0b9f0c07116d0cb00a240b910bd00a760fd20bfe0d5a0db5,0x108c10da0d5d0c1a0c0110ff0bbd0f390b77101609d810ba0d68113e0c090d920fce0bd80c790ca60c8a11760d030ba011670dfe0d1e10340e490bd010490f680d210d12,0xcd811350a0308e209990d820a350ba1074e0cb206490d500a2e0c190aea08360b160be50c1109e507740f7f07db090f0e170afb08ba0a7408ed07cf0c460c550b8a08a8]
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
    M10R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M10Norm.T0

namespace RectangularH3.BandCoordinate1522.M10Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M10Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0x10c313220e8f10080fc7147c0f4e0f220c47113b0c1413830e0414bc11200d31105c0f7910d70fa60c4d15110de20cc215a811040e310dfb0cfc0b75124612ea0dd10deb,0xe8d0b5d0ba80ca80eae11750b430d4c09ca0d850a1d0eeb0a570efb08e609580c0a0a3e0b380b500a6d0ebd09bd0bbb0eeb0ae30cda0da60c7d0b800d8d0d93086409ed,0x6e10a0f09ac082507bb09da081b0ab307e00cc406eb0be80a710a610901075d09f0059b070905ee09ca0d3a08a207240c4d0a8407a309cd0aea06870ade073b0a6b0ae5,0x10c8140a0f4d0e680b7c10810f9d0e5f0a5c11380b5110d50d5613c810b30db6100c100f0ef40f100c1f15f00c700e9f13a00e430a3610c313230d2f10fd10fb0e77103c,0xf7c121f0f5111bc0c7c12550e760ea40bc910880dfa13320ecc11a80f330bf0114e0c1a0d480c840d1d13b90ccf0bde144e0e7a0b6d0d8b0d9a0cf4121d0fc30f9d0fae,0x1292132a10c30ff40cee120e0d4a10af0d81129f0bd7134810f712bd0f340e7411a90c7b0cb80d2a0e6314eb0ee00de8143e0e300a4610450fda0c20120711930ff90f89]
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
    M10R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M10Norm.T6

namespace RectangularH3.BandCoordinate1522.M10Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M10Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x1400000000000000960000000000000000010300000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000,0xcd60cdb0c670dc40ed912380b510ef30ba910ff0a00105c0e9f0e0c0adf0b0c0fd30b0e09ea0cfc0cb6110b0e8f0ce411650c020a240e160c3e0a650f260cfb0aa00e00,0x13c0119e0f73101b0e2911b00e690ea80b2c12c70d9812140ea211560ea40b9e0fe70d4b0dc00f090da112cd0b7d0cc915240cb20cf411530fcb0b0d11b211fb0be70ce1,0xfc40f690d500bf50e44101e0b070f780d1e0f3a093e0fae0d45106b09f60b2c0e0c0ae10c040b2b0d4f11ed0d36097411bc0f080b8f0c610ae609580df20e780c450b4d,0xdbf0d090df80c1d0dac0f180ab00ebd0b730ea9096b0eba0cf80df309e00bf90d510a090a180b4d0caa0fa90bb80a77106e0e180b6c0f2a0ec50a4f0c410da10c0b0d03,0x106a119c1001104f0f87128f0e6911020d7d0d6a0c4413190cb7149d0d9a0ec50f4709810b750d250c2414b70dc70ca112b910760d700d0f0c820dd310620f720f050eb5]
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
    M10R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M10Norm.T12

namespace RectangularH3.BandCoordinate1522.M10Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M10Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0xc900f940cce0b910c920f9e0b9b0da70a8f0b8d08a70e8b0d000e950ca50a140cf70c070c240c450c8c0ff00b24086012390e5a08dc0d5a0e3d09340d3b0e6f0c900d1e,0x12f713230e340e1b0c1313a60ec70da40a5010cd0b8011990ca9137611a50cfa0fa10d940dfe0e7e0c2714790d990eb9138a0eab0c7a0dea0ee20ac311d512810c790eaa,0x113c110010ef0d300acc10a00d25105c0cb811730bc813110f0011da0d640c650f940aab0df70a970f9512230cbd0af313090cf50ab0113c11d10a9111f10f250e950f6b,0x3001c000400050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1a501040088012100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M10R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M10Norm.T18

namespace RectangularH3.BandCoordinate1522.M10Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 10 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M10R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M10R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M10R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M10R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M10R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M10R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M10R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M10R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M10Norm


namespace RectangularH3.BandCoordinate1522.M10Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 5)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 5) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 5) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 5) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 5) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M10Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M10Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark10_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 10) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 10 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark10_arm_containment1552
end RectangularH3.BandCoordinate1522
