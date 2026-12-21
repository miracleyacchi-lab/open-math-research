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
namespace M14R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0x9287b1463e09eaac87432b36b73f4421f0bb9c42c9330b8695aac8ded751680c31d2e38c588fab8faff9b,0xe24ac8af6e287ad0d7e46a4ec325a294c3a452158979ec916f7da0cc9dc18630bed5e8c6a856be072389f,0xf159e5c9709e63eb3c5e48d5446057813c074e5d2d574342ff584f33c4a26da201f10873a8e1da45a5efe,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe86404066f,0x3ec396ec1880000000,0x6069a49800000000000000000]
private def quoData : Array Nat := #[0x14601a702770112024b00990114021302290224010702970225018f01aa01bc0227011c02be019702ba022d028002d3017b019a027301d3003b02b7035601450282020f,0x31b020c03be04ef04fa036d03da01cd044f052a01a303f302e404a4032c044b01af032903a4035d011401cb03440272026a050f028e0344053403470430035c03ba050f,0x2f501bc00d4010c035a01010373031d0216020001f1027900f3034200c10142023c0273021e026b010c0342017601b6028b00a1017c027602eb0117010702e0014d02d8,0x100000000,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 14 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 14 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 14 (row i)) nn res quo word words_read
    (fun i => raw_fit 14 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M14R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M14R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0xb713b9429a0000000000000000000000000,0x604e54980100000000000000000000000000000000000,0x942ec189cb000000000000000000000000000000000000000000000,0xb713b940810000000000000000000000000000000000000000000000000000000,0x4efecbb29a00000000000000000000000000000000000000000000000000000000000000000,0x4efecbb001000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 14 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 14 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 14 (row i)) nn res quo word words_read
    (fun i => raw_fit 14 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M14R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M14R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0xd4519f15a83eababd04d2969990c2a2c3cd21c66415cd09fb37bd737d4e8c79d66a787ac71facd44d77d9,0xac2fc56cc84ca1e6302e08cf1312f61ea2ae8e223326df9b0f0827713e60aa999c834b77c56c07a737403,0x60987ab9dbedcc8e3d6fbf6c246509a86a73fc99a9d5626045c24481df35931747c6a691e676f50fac66d,0xb2c7644996a57af609b0beadc55f3d08f20da891d6cf31eded131e4074534d04dc01bfea2264b2d0de947,0x500000000040c000000000000000eb00000000000000000000000000000000000001b20000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b48a02b30e693d9554bec56c54974adb31b2ca366d594]
private def quoData : Array Nat := #[0x1cf02e5031f02b20264018f03e6026a0333017003f2039a03f2030d025c023e03b3012e01c80389026205a1044d043c02320367038602f7004b035d033e02ee04ac030b,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1da02210324027204d501be002101fc0317051500f9040b02fc03540331041203c2030c033a01fb0240038503f9033c00f302a8055e0425034b04780414005b0237036e,0x13d00bc005b003f0288000d01d800a4005e0164014c00a500a3020000b80176025e010c026501ac0085016e0164001900a900da025c0021007901600231002701ad0214,0x0,0x10000000000000000000000000000000000000000000000000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 14 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 14 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 14 (row i)) nn res quo word words_read
    (fun i => raw_fit 14 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M14R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M14R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x140000000010300000000000000000000000000000000000000000000000000001b2000000001700000,0x75b2a9e093390b54cae22d5ce306aa33ae61834587114859f2bf60df49aa2644a71d933ba65eb557d1640,0x5a054e2aca8a9fbbfcc9ad87af290004952516e4e68900927f272b28c5f66587bac7b76bd4da1828c6643,0xd79e4ccba0c16da96235c65611f37cc1bc06890e48c1397104aeb3d69053ea755b54ab575ea9cf378311e,0x500000000040c0000000000040000000000000000000000000000c6000000000000000000000000000000,0x3dba280357ae85843fafce6e927a723e6781361c23773d1f29e3bb5fc13c9d24c7629f53da6be3628e2c3]
private def quoData : Array Nat := #[0x0,0x492045c03f402d803f4046c050104f106ea038c071f08730473056705770617042805be03ef07000623059a0573080706d902b906e905fe04d6076f04bc03550246057d,0xaa024e015d0274011901b9025d02f101f9024f000101bf017d03260046010c011f003e025002da00b3004f00af01bd013d02f300b500c800e7004d02a801ad01710272,0x0,0x0,0x506015e02dc035d062a02340571030103db046f018203620153046401e702b4012303dd0445028f0130022b0214016c03bc02c8004c031105f501c602bc0586037c0521]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 14 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 14 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 14 (row i)) nn res quo word words_read
    (fun i => raw_fit 14 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M14R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M14Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0x92800007b000014400023e000009c0002aa0000c8400034300002b000036b000073c000344000021c00030b0000b9c0000420000c900003300000b840002950000aac00008d0000ed400035100006800000c300001d00002e300008c40001880000fa800038f0000afc00039b,0xe240000ac00008ac00036e00002840003ad00000d40003e400006a40000ec00003240001a2000094c00003a0000450000215000089400039e0000c9000016f00007d800020c0000c9c0001c1000086000030b0000ed40001e80000c6800028500006bc000207000023800009f,0xf1400019e00005c800017000009e400023e0000b3c00005e000048c000154000046000005700008100003c0000074c00025d00002d400017400003400002ff00005840000f300003c40000a200006d800022000001f0000108000073800028e00001d80002450000a5c0002fe,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e84000240000040400026f,0x3ec00003940002ec00001880000000000000000000,0x60400029a0000498000000000000000000000000000000000000000000000,0xb7000013b000094000029a00000000000000000000000000000000000000000000000000000000000000000,0x6040000e500004980000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9400002ec00001880001cb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xb7000013b000094000008100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4ec0003ec0000bb000029a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4ec0003ec0000bb0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xd440001190000f140001a800003e80002ba0000bd000004d0000294000299000090c00002a00002c00003cd000021c00006600004140001cd000009c0003b300007bc00017300007d40000e80000c780001d600006a40003870000ac400031f0000acc0001440000d740003d9,0xac00002fc000056c0000c800004c800021e000063000002e000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0002600000aa80001990000c8000034b000077c0000560000c040003a70000374000003,0x6080001870000ab80001db0000edc0000c80000e3c00016f0000bf40002c200004640001090000a840002a700003fc0000990000a9c00015600002600000450000c2400004800001dc000335000093000017400007c40002a6000091c00026700006f400010f0000ac400026d,0xb2c00007600004480001960000a540003af00006080001b00000be80002dc000055c00033d000008c0003200000da80000910000d6c0000f300001ec0001ed00001300001e4000007400005300004d000004d0000c000001bf0000ea000022600004b00002d00000de8000147,0x5000000000000000000000000040c0000000000000000000000000000000000000000000eb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b200000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b480000a000002b000030e00006900003d900005540000be0000c540002c5000049400034a0000db000031b00002c800023600006d4000194,0x14000000000000000000000000103000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2000000000000000000000000170000000000000,0x75800032a00009e000009300003900000b500004c80002e200002d40001ce00003040002aa00003380002e60000180000345000087000011400008580001f20000bf400020d0000f480001aa000026400004a000071c00019300003b80002650000eb40001570000d14000240,0x5a00000540000e280002ca00008a80001fb0000bfc0000c90000ad800007a0000f28000100000004800015200005140002e40000e68000090000009000027f00002700002b200008c40001f6000065800007b0000ac40003b700006bc00014d0000a180000280000c64000243,0xd780001e40000cc80003a00000c140002da00009600002350000c6400016100001f000037c0000c180003c0000068800010e000048c00001300009700001040000ae800033d00006900000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0x5000000000000000000000000040c000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000c6000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3d80003a200008000003570000ae8000058000043c0003af0000ce40002e9000027800027200003e4000278000013400021c00002340003730000d1c0003290000e380003b50000fc000013c00009d000024c000076000029f000053c0001a60000be000036200008e00002c3]
def rd : Array Nat := #[0xa042d1b400b79e9754009f8c986c00c640000000000000000000000000000000000000000000000000001,0x8efd811c00489de38000d6591e1c00e280000000000000000000000000000000000000000000000000400,0xd6486580006cc9ab3c005909aeb400b840000000000000000000000000000000000000000000000100000,0x61279c58007e4a80a8003d0b919800ec40000000000000000000000000000000000000000000040000000,0xc339046c0006b846f0006903f3b800d1c0000000000000000000000000000000000000000010000000000,0x862ed2c00097d259b0002e96a258001800000000000000000000000000000000000000004000000000000,0x1cecfe1800694cc62000a5305138004e00000000000000000000000000000000000001000000000000000,0x9040620c002dd0d9ec00795eb118007cc0000000000000000000000000000000000400000000000000000,0x45c97f0c00b26212d80010c2f288004980000000000000000000000000000000100000000000000000000,0x62ecd61c00c5650d040032f12c50009080000000000000000000000000000040000000000000000000000,0xb68950c800a1c9f87800f3b597b800b300000000000000000000000000010000000000000000000000000,0x4f08fe30008232f9500051e0d99800b4c0000000000000000000000004000000000000000000000000000,0x580000000810000000000212000000000000000000000000000001000000000000000000000000000000,0xd9ee8f200060da7494008208b12800d400000000000000000000400000000000000000000000000000000,0xf1ccb3d000dc2023800016264a1c00df00000000000000000100000000000000000000000000000000000,0xbef7dee800978b4134000babc934003680000000000000040000000000000000000000000000000000000,0xe78ca770004396810000ab562eb800e740000000000010000000000000000000000000000000000000000,0x95efad18002253eebc00ad1c34a000d2c0000000004000000000000000000000000000000000000000000,0x62c64d54009d9cc4d00025d6a68000d000000001000000000000000000000000000000000000000000000,0xe74d7f240017e3208c00b699dab800be40000400000000000000000000000000000000000000000000000,0x3ab6f8d400cbd0e32c001fb9f76c00ef80100000000000000000000000000000000000000000000000000,0x1ee7c804010000000000000000000000000000000000000000000000000000000,0x334fdadc0100000000000000000000000000000000000000000000000000000000000000000,0x4efecbb001000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x43a9be719943051c0b1ff6a05a4302d50685efb4732fc8e7dde31e611961,0xf57be9137f0d531620132e4be23901cc9868bee497ca94716a9860f08f0b,0x3e4493e13cd8203738b82a2212be489e30d9a14e04b14d348e0fc695aed3,0x90c0670cbd99cdd8876afa51b77dc2167b8c3248436094899e07c5f272f4,0xa84e1a743bc2b8af2eec14394aef7947b3524e13cd524bde8cf2f93b5cd7,0xa634f75e6e77899b355ea9e938c6fb6e2f701db255ec4f0872d8df40ccdc,0x8fc7c20c35310a84b7d0e9f3d01fe01aaa5107d6e86f6d25eab64ceb9496,0xf0725daaa1aece82a9cd016ca4b04b76c3c613c6eadc4416ac35343e61e5,0x7430365b66af9cd94522a1c91ba89acda8b189cd8fa380292850d644594,0xd057e2a1bd6364f8ecc65b9f87fe77689baf01bf80a40e94e53281e0928a,0xc3b7e6c2c88835215b92197384054a21910df0bf3d20250787d1603812e1,0xd7811890391cee30811317f7238dd2f75411154165fece9c4441cbae429d,0x27d0000000000000000000000000000000000000000000000000000000,0xd7e38112a7c9dc68a2f89d09ed6f106321717340500888bdd29e4549d7b3,0xbe0c627f5f61c4a3a436612658dda9c09cb13c304e54292ec3c5989bcba9,0xc888fc59540028a66c17c78ccc64943078eca78769c81a89a304de79e930,0x41ba6c0d4d6f078ccfa6f2fa95c8f69107c6661499c96c82d9222033367f,0x763bd14c26e35e3beee93cf137ce743405fbe670af8ecbd0e6158b785210,0xb3b2f178d5928467361945bb86791280b6ab6392202b15720aada4af501,0x930ca7ff2b0f035e860ccc80e37ee92226c57497efcf442df138acb6602c,0x1963ce2ed49f446948a006049e53cddf625245ce896b5e9b2194b0b4fe39,0xc580000000000000000000000,0x1610000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M14Norm

namespace RectangularH3.BandCoordinate1522.M14Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M14Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0x12a71199142a0f970e870f910fbb0cad10330cdd0aa710bc0de517790d350cef100309440b3b0f7b0f2c126d0e1f0a4812f50e9e0e46141c1064126810f7111910f30eda,0xd320e2c0ed40e030bdf0bc30d010cb60e060aac09df0c8009c510a008b80b100c7d09780a480ced0c400e7e0dde082f0d910aa509550f170a620af70e4c0d250d230d93,0xbda0bf80cd109df087c0c7e0c9f0c27096f0a30086b09d906f40d39063c087b0aa7085e08180abb0d050a420d4b0a990b31096a09c70d800a4e0b4f0c8c09f10c3b0b56,0xd3a0b0d0c0e0b900aff0f970e760dcf0c670c9609370dac074c114709e4093d0c7309b70a3c0d1e0c210cbd0c5c098d0c1908ea0b920f690d1f0e010dac0e160e370b8e,0x13fe154f159e121b101e12e912d1127a10110dcb0a03109d10e417ae0b4d1036107d0df70f95120d13011399121b0bef160b133b0fae169b116014dc139712e911c311f1,0x109210cc12a40f170f5d0fe510d20e8a0ee80c520a120ee80bdd146e0b060d1e0f4f09f70ad20fd10fb012460f4e0ada127a0ec60df8118f0e8d0ee710da0f8d10fb0fac]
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
    M14R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M14Norm.T0

namespace RectangularH3.BandCoordinate1522.M14Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M14Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xd460a7d0f330cce0b940ef60d980de30cf60bf5076f0b640bc212a908a109a00dbb0a9d09100b860e210cd20d3c092e0ed30c970c4e0f410df30fd30cf90c240da70d11,0x11930f20118510950e570d580e180f880f1d0c4409180e0e0d9013fd09630ec10e130d4e0ec00df710d2100711370bfe0f560dc50e38118c0d42105d10720f490f1d0e3b,0xb280d1c0d900a4d08070b320af809d50aa808410937091b080a0bb7060308640c5c0704070a0a650c170bae0c10090b0c0f09b4085c0ff20af60c6f0b3109360b160aee,0xbca0d450cec0b670a420b5e0c740b6c0c8c0bcc0a150b8407100ece07cc092d0bac09fd09d00d000c980cdd0ce40a3a0d6a0aad0ac210410b570b560db90c4d0d010c40,0xe790dd610bc0efb0cf70d8e0f470f5510660d540ac90ea50b47124409c40bed0e3d0b7e0c320d07105a0f1711380c0d0f310c240bdf13ba0c8b104511aa0e3f0f000f6e,0xd690df00eda0d430a2b0c990bac0dbc0b250b3d05e60b1309e00e3d077007db0a5f0be10ba80a400fce0b910edd0bdc0e080d190bd30d860af70b4f0d2d0cba0b190b8f]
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
    M14R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M14Norm.T6

namespace RectangularH3.BandCoordinate1522.M14Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M14Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0xca00000000000000a30000000000000000000200000000000000000000000000000000000000000000007d000000000000000000000000000000000000000000000000,0x116710e712230fef0bf911680fec11810d480e130b2211370a92153c0c9f0ee010b30ea00f10125c0ee711ee12820c3e113c0d2b0f52160a103010b8149811c0115f1058,0x101f0f9f11d2101d0c500fe90f7b10b20e4b0d2c0a800f9d0a3b114a0bdc0c80104f0dac0dba0f720f410fb7119f0cd110920d410e20145c0ee50f0d12e110000ff00fe7,0xef60c220bde0da50cb611150cdb0d670de50ad0089b0d4b09d410710aab0ae70af90ac00c1b0d0e0a2d0de60a5107d80e450cbb0dfe0f860d260bf60c220f320c040984,0x119d0e35104f0e340ebf0e020f7e0c5d0e900cda09c30e520b08139b0b340aa70fb809ae0a720d6d0d030e480b230a1d0fb60cea0db711e40fc311a20dfb0f3f10470d47,0xe6b0d8e0db60b4f0a600ab80be70be50b280bb308fc0b50094e1001075b0ac10c9b0b290af90cea0d190c7f0cdb0a730d630b660ba410200cd50e8d0dbe0c680d4d0c41]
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
    M14R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M14Norm.T12

namespace RectangularH3.BandCoordinate1522.M14Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M14Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0x12dd0d1b139110280dc2117f0fe40ce110260be00c320eee0c9314910bb40ce50f5c09aa0ad50ed80cb310cd0d9b093711620d490f4014730fbe11ef10f00ec910440e36,0xf5f0b850f200e5f0cb20f7d0dee0b7a0d67099e0a980ace085e0f7608930af30dbe095608c50f390a7a0f7f0b5506b30e970bf00c6e109e0e9b0f7f0bab0cf80e850c91,0x138c116813d20ed60c4710ee109a0cdd0ba30ab80ab20e790ba4147a0b8b0dca0e0b0aa20cdb110d0ed9116310210b5812b40f8b0e1f13e50e5e1050120f0fe60ff90f27,0x23d00f601cf00650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6e015f010500e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M14R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M14Norm.T18

namespace RectangularH3.BandCoordinate1522.M14Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 14 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M14R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M14R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M14R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M14R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M14R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M14R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M14R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M14R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M14Norm


namespace RectangularH3.BandCoordinate1522.M14Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 9)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 9) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 9) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 9) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 9) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M14Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M14Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark14_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 14) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 14 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark14_arm_containment1552
end RectangularH3.BandCoordinate1522
