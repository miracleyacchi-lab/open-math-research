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
namespace M2R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0x6b046f4cc4711018c4fa32aacbbee7c396a23f3d0ef1df854870ef93c0a37bd439944b28b0b3b6844e7af,0xd6e2ba34a349babd587388a028ad32b4d27ebe181b7d60a0a105e9947ca48e8ef3a3a0df6fa59db74bee8,0x5f036b961881a23d76dcb023b9a3ba1ca3a3c3ca2b1178cc18465614b2ed6cba1a06ebb54a0d8d2cbf1e2,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe85f3f7cfd,0x39ff0e96b840000000,0x7130273400000000000000000]
private def quoData : Array Nat := #[0x290025402e801c2049d00a302d602840299034f025502f00301035302560314043a01db04ef02c9032503ba03c2030802300288047b01fa00a903f9057a0183045a03a0,0x2d5020c035b04b80478031c03b601f203f504c4013c038602bf044f02b703be018902b00374032800f0019702e00230021104e0022102dd04a202c203e7032f038504b4,0x29301ce010100e90337010d039502f801f601e8022102930102036500c601390281024801e802cd00eb036c01c701b9025400eb01a9025f027b011b011402ed01a20318,0x100000001,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 2 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 2 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 2 (row i)) nn res quo word words_read
    (fun i => raw_fit 2 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M2R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M2R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0xa7d8381b020000000000000000000000000,0x713c37340100000000000000000000000000000000000,0x81a96b858e000000000000000000000000000000000000000000000,0xa7d838182f0000000000000000000000000000000000000000000000000000000,0x60f9fa5b0200000000000000000000000000000000000000000000000000000000000000000,0x60f9fa5801000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 2 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 2 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 2 (row i)) nn res quo word words_read
    (fun i => raw_fit 2 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M2R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M2R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0xf2ec9b1d69f1253937168f2bb55b60a6b08cbc509eb85481945630a516f50c26f8cbb86d5e33c62eac73c,0xac2fc56cc84ca1e6338f08cf1312f61ea2ae8e223326df9b0f0827713d59aa867c834b77c56c07a737403,0x7e0b3f9887cc92c8c44e491b61470082dd8b92db207691d66ece91eba9c5a2bcf5e9f9880457d718e46c6,0xda80d29efb58ec7c6c7495685a5920ee6e2d23093c336015a646b488bc45b3aacf7c5ce70817d76294a2f,0xa3400000001cc000000000000000f8000000000000000000000000000000000000037c0000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b49812b30e693d9554bec56c54974a5171b2ca36d5994]
private def quoData : Array Nat := #[0x3c0086008100610067004e00ba00690085003e00be00ad009b0092005d005d00b7003a003b00bd005700f800c500ae004d009100ac0080000e008f007a007b00c5009f,0x10000000000000000000000000000000000000000,0x2e003e005c003d0084002f0003003c0057008d001a0074004f00580053006b006a0050005e00390045005b006e005d001800450094006f0052007d0076000a00400061,0x260017000b0007004f000100390014000b002b002800140013003e0016002d004a0020004b00340010002c002b00030014001a00490004000e002b0045000400340041,0x0,0x10000000000000000000000000000000000000000000100000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 2 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 2 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 2 (row i)) nn res quo word words_read
    (fun i => raw_fit 2 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M2R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M2R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x28d0000000073000000000000000000000000000000000000000000000000000037c00000001b800000,0xdf665c637a89e8dad35506fbd39adf6898631a4661b176c4b2201d440ab756091ced82f4456d3345e31ed,0xdb79c1bc1871adfa149be24dd7c55651a2f29984e254c64c9894ad0a73196a665e6a29d9238f10105e05e,0xd79e4ccba0c16da96235c65613a37cc4fc06890e48c1397104aeb3d27453ea755b54ab575ea9cf378311e,0xa3400000001cc0000000000700000000000000000000000000003b0000000000000000000000000000000,0xcaf61c448d90710bb87a4ea482a543d1007218743d59a1d8841cc465e6c06d3dbb9a79b40fc788ae2860e]
private def quoData : Array Nat := #[0x0,0xbe00ba00790086009500a400c800c50115007b011a013e00b800a900bd00d500ad00d6008200f300e400f300c9012d00d80056011700ef00d0012000920062004d00be,0x1000380022003d001b002a003a0049003000390000002b0025004e0007001a001c000600390047001100070011002b001f004900110013001600070041002a0024003d,0x100000000000000000000000000000000000000000000,0x0,0xd8003c0050006700f9004100d500a0008800a60037007c002700c30039005b003e00a100b0006400330076003e003b00ae0045000a008300e9002f005a00df006800bc]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 2 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 2 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 2 (row i)) nn res quo word words_read
    (fun i => raw_fit 2 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M2R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M2Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0x6b00000460000f4c0000c4000071000010100008c40000fa00003280002ac0000bbc0002e70000c3800016a000023c00033d00000ec00031d0000f84000148000070c0002f900003c00000a300007bc000143000099400004b000028800030b00003b400028400004e40003af,0xd6c00022b0000a340000a300004980003ab0000d58000073000088800020200008ac0001320000b4c0001270000ebc00021800001b40003d600000a00000a1000005c000299000047c0000a400008e80000ef00003a00003a00000df40002fa000059c0001b700004bc0002e8,0x5f00000360000b9400021800008180002230000d740002dc0000b0000023b00009a00003ba00001c800023a00003c00003ca00002b000011700008cc000018000046400016100004b00002ed00006c80003a10000a040002eb0000b540000a00000d8c00012c0000bf00001e2,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e840001f30000f7c0000fd,0x39f0000f0c0002960000b840000000000000000000,0x7100003020000734000000000000000000000000000000000000000000000,0xa7c000183000081800030200000000000000000000000000000000000000000000000000000000000000000,0x7100003c300007340000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8180002960000b8400018e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xa7c000183000081800002f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x60c00039f0000a580003020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x60c00039f0000a58000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xf2c0002c90000b1c0001690000f10000253000093400031600008f00002bb00005580003600000a680003080000cbc00005000009e80003850000480000194000056000030a00005140002f500000c000026f00008c80003b800006d40001e300003c400022e0000ac400033c,0xac00002fc000056c0000c800004c800021e000063000038f000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0001590000aa80000670000c8000034b000077c0000560000c040003a70000374000003,0x7e00000b30000f980000870000cc800012c00008c400004e00004900001b60000144000300000082c0001d80000b900002db000020400036900001d400026e0000ce800011e0000ba80001c50000a280003cf00005e80001f9000088000004500007d40003180000e440002c6,0xda800000d000029c0002fb000058c0002c70000c6c00007400009540002850000a580001200000ee40002e20000d2000030900003c000033600000140001a6000046800034800008bc0000450000b380002ac0000f7c00005c0000e7000008100007d4000362000094800022f,0xa34000000000000000000000001cc0000000000000000000000000000000000000000000f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037c00000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800018100002b000030e00006900003d900005540000be0000c540002c5000049400034a000051400031b00002c80002360000d58000194,0x28d000000000000000000000000730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037c000000000000000000000001b80000000000000,0xdf40002650000c6000037a000089c00028d0000ad0000355000006c0003bd00003980002df00006880001860000318000246000061800031700006c40000b200002000001d400004080002b700005600000910000cec0001820000f440000560000d300003450000e300001ed,0xdb400039c00001bc00001800007180002df0000a1400009b0000e240000dd00007c4000156000051800022f00002980001840000e2400014c000064c00009800009480002d00000a7000031900006a40002650000e680002290000d900002380000f1000001000005e000005e,0xd780001e40000cc80003a00000c140002da00009600002350000c6400016100003a000037c0000c4c0003c0000068800010e000048c00001300009700001040000ae800033d00002740000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0xa34000000000000000000000001cc000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000003b0000000000000000000000000000000000000000000000000000000000000000000000000000000,0xcac0003610000c4400008d00009040003100000bb800007a00004e800024800002a40001430000d10000007000021800007400003d400019a00001d800008400001cc00004600005e40002c000006d00003db0000b980002790000b400000fc00007880000ae000028400020e]
def rd : Array Nat := #[0xac57423400d28ccb4c003036c384006900000000000000000000000000000000000000000000000000001,0xa9a2b18c00d3e538d000bf1dd490006b40000000000000000000000000000000000000000000000000400,0xba2f59b400cf5e15740023b3e24c0017c0000000000000000000000000000000000000000000000100000,0x85f40b80006ce56a6c0084bda310004dc0000000000000000000000000000000000000000000040000000,0x53da1560005f498a70005029ece8001a40000000000000000000000000000000000000000010000000000,0x61dbbb6000e27e156c006549a0a8002d00000000000000000000000000000000000000004000000000000,0x5bb6b62c00ee42820c00a80221c4007780000000000000000000000000000000000001000000000000000,0xdb562a1c00f9e4175000988ef76c008b00000000000000000000000000000000000400000000000000000,0x2caf071400f26344a8006189849c003cc0000000000000000000000000000000100000000000000000000,0x411a988000cbcd4a480096a01ca800f280000000000000000000000000000040000000000000000000000,0xef3823400093fb571c0047f8bd600090c0000000000000000000000000010000000000000000000000000,0xdc11aa30004f88112c0027829158002800000000000000000000000004000000000000000000000000000,0x540000000d50000000000335000000000000000000000000000001000000000000000000000000000000,0xd1685a9c006c5d36e400793653b4006400000000000000000000400000000000000000000000000000000,0x769548e0001bfb1168008613f8ac001700000000000000000100000000000000000000000000000000000,0x50f81d580012b8b354002547b92000ec40000000000000040000000000000000000000000000000000000,0x1ba1e440009c64e540039832ebc002100000000000010000000000000000000000000000000000000000,0x965900f000ab6d643c000f138aa0000400000000004000000000000000000000000000000000000000000,0x8771b66400d82c101c00be6b507400c040000001000000000000000000000000000000000000000000000,0xb76ca05800479b333800ce2e5db40096c0000400000000000000000000000000000000000000000000000,0xe7f9dbec00b650bda4007f74d57400e300100000000000000000000000000000000000000000000000000,0xda5f6ae8010000000000000000000000000000000000000000000000000000000,0x6b4591140100000000000000000000000000000000000000000000000000000000000000000,0x60f9fa5801000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x6e77bc7097a3c12adf5da4f0f8fb6e57facc323171857db96aa2bb76c50f,0xb1466e0b3d65af8a9117e013f56814c93d5f102d56edb2824fb671320e18,0xe155f33b1091796db07fa77169f8db2dc0b50f0423c66a0e3ece68b0eded,0xc3cf43530adddd79c6b98c8d99604d251902594257c964720362f48f85ab,0xf66a0622cab9b5575683407b28318b463ef222d8f629ba9f63a4e826d63b,0x73f6aabd68f25b4bab85834831eecbf8a6f4e9e95dbde624ea145d296fe9,0x5c9375ebabcff362294ba9dd6e521b51bdeccb64be863594c994444427d7,0x9595c6e281eeacfcb22bf64c89fa40974b3eef0c737a10abcc8af1d38591,0xd12ee43a2a6f70bf86ea03aa56ec784276629de590bbb5fdda5bb6f204f0,0x686342220045bb7f43983383accadff5e6b9656dd97ec9c367b63861e26e,0x20317163ba8c9b8b1d253e9ba60549c7c70ba9ce29866e71bfa1b4624ad5,0xaf7b9467a5e3ce8de3145c03a9a77aba6c3c0d147370d80e4a704b79e305,0x2ab0000000000000000000000000000000000000000000000000000000,0x54f97a3e64bb2167951f38a8eec71a52698dad67cc1ddb47d94a5dc1f5d8,0x3eb0b7d6b55d5e6cf80014d90d50c6922298a43eec34fda24fb27cd25e80,0x99304813061717de8f29e0eb461828c9dc9b9f737fa3df886c7cf5924f49,0x7304ebb8ed4605f0dbca28e211d18fbc4427f279e0d32d4e8072833ab736,0xdcaa913a24ee91b1ba050ba88ef32332617bfa60519b4ae2fc2ce0197c4b,0x62451ad0319915abe4789efe59d69ac78a4c4f0c1b9475314f9d03435703,0x917349dc1333346830ef8e7e39239fdf7645ce5ef4a833cc71a6552d1b85,0x87bc8e160c391f015d9129a9aece4510f7649178f649cdf95ca848422532,0xabc0000000000000000000000,0x3cb0000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M2Norm

namespace RectangularH3.BandCoordinate1522.M2Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M2Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0x170310bd17a70f3212a3142f1536127e1104107b0cc5155712f812f2111111a40bcf128f0c7e0adb0be916b50c220c9e1313164a1369126712c60e0412ad12e013f80f38,0x138e135c13a80dc80f1c139b13950ef411eb0de60d6311ac11500f2c0b1d0feb0bad0dd50bfe08af0d6e13b50d5a0ca311eb134a126a116412870c92136b10a410990bf9,0x139713af131e0c7c0ea70fd211190d060ecd0dc00b95126b12a20fe10e6411ee0c420fd70bb30ab10be0135f0d820cd3128d151b133014a813480b9213de11ce12470d26,0x148411af134e0bf60dab131c13cd0d890da60e500c3c1060105b0dee0d4c10b90ad7118e0b64087108b7122f0b260cd2105e10ba124413eb15230e81130f0fad0fb20d39,0x158913b516a10b8c1178147514de0ffc0dfa0eea0aad134112a1103c0eee11110ca414190d7209a00d2e144a0e050f7d11b214dc12f5163614e60e8c1498118a11ad0e77,0x16f0123516d10d320fb711af12db0de60ca50f640c61108611670eeb0bfe0ef30a1811880b9a08790b9d16520ad00db30eaa0ffd116e0ff210900fb10e2410690f5f0efb]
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
    M2R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M2Norm.T0

namespace RectangularH3.BandCoordinate1522.M2Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M2Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0x1474122d126f0aee0f4f134e12d10fdf0e310f430c5311ff1211112b0ff2103a0bee13850eae09c40a8513710b5d0b810fca0f24131f108b10da0b761196123b0f2a0ce0,0x1689146c14b30f240f66121813140f9210e1107e0e2512fd12d711ed0f6511ee0cf8121d0cb70a3d0c96163a0da00f9810ec120713dd15de165a0e9f151d12ca12870db5,0x107110a411cb09960d950f5b100b0d040b160a37089c0e760ca40b8809490d9a0a2c0d2709ef08380b5511130b4f0dcc0df111030e0212570f070bfe0f360cef0e4b0a22,0x11ff14ed14400abf0d530f1f0fc10fce0dc50bd30b9b11160df20e290b780e800c6f0fce0d91094f0b5714760b740dc70ed510a60f8815ae0ff60f55111a0f080f2e0b3a,0x118910e3119309e70c190c7e0e2d0be00e0f0c2c0bc20ffd0d4c0d510a4b0f4e0ac70d120b3b07e70a1112bf0a9f0b040ebe10e80fe20fe10f240b79106a0d210f530af8,0x18de162d15dd0c49106c13ae13ad100c0f6d0ffc0d9211a711fa0f1b0d510ed90dbb133a0cff0a2f0ba618730c960f66102b1126134a140b13be1134120b105e10660e72]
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
    M2R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M2Norm.T6

namespace RectangularH3.BandCoordinate1522.M2Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M2Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x1ba000000000000004d0000000000000000004b00000000000000000000000000000000000000000000027f000000000000000000000000000000000000000000000000,0x1536117712960b73102e1103111810040dc40e460ae512690e7a0f560da00e190ba011ed0de00a230b4a14ab0a8f0d640f8e11481232144312830c8c12a1112a0fb00bee,0x11d711ab11c20b230d790efb0fa00f3a0e1b0b8e0b4211ef0cfe0d330a700f590bfa0f5f0eb6093f0c6514e20ba10cf310f811fe108312050f790b2a12080f0a0faa0a89,0x14761146154e0c270ec4104e12590bfc10740d760dc61121127310cd0db412810b4310110c360a1a0d6015cb0d510c1b13281621133b0f2f101d0dea10771008108d0d4b,0xe640c7912f607a30ab80b600c6e07b60abc0ab6084c0d060ec70c880b630aba077f0ebb09b905ce08e40d04083507670cc70e0d0c350b990c830d7d0bf50b8f0a7d0b1f,0x145a109e11f108a20eb4114e11440e390b920e8d094710120d920d440e860cb3095a10fd0a600844081f0fff09e80ec70cdb0fa51101141b13590b1511790e300d960bb2]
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
    M2R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M2Norm.T12

namespace RectangularH3.BandCoordinate1522.M2Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M2Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0x133b11ba15660cf10f420e580f900d340d880e500b251295131d10601011100f09c710cc0b640b8c0c4a12e90baf0a2d111b117110430fba0f1a0b100f2c132c116f0e57,0x16fe140118360c0c11ee138714030f720eb00f870c0e140214d3111b125610f30b26165e0d640b550d51172d0d300c3e11b31307108d13890ff50ceb0f311410118b1107,0x11dd0efb101a09050e4210180ef30e3e0bce0aa0073410470e2a0e6e0d440b0f0a5d0ef90c95087a0a0311fc0961096f0f38109c0f890ed10ce909870f430ec60c9e0958,0x1c80107016000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x174037c027d02e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M2R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M2Norm.T18

namespace RectangularH3.BandCoordinate1522.M2Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 2 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M2R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M2R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M2R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M2R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M2R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M2R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M2R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M2R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M2Norm


namespace RectangularH3.BandCoordinate1522.M2Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inl 2)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inl 2) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inl 2) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inl 2) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inl 2) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M2Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M2Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark2_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 2) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 2 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark2_arm_containment1552
end RectangularH3.BandCoordinate1522
