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
namespace M9R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0x2b76b8a13149e4476aa67ebdeeaea19b753144629e72c6e6db42708895d1df39905d90a40a88cfc147b6c,0xbb7b809eeeaa2b2341e8f05280fa799cd58b3995506312bcd5c71b384e14c91ddbe99b18bbca4245e13b,0x825a35adcf7fa55b3851f1a8cec9c377164585942dfab651f9037091567a6ad9aadd21c8643648aa7b811,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe86fb4b731,0xb6445384900000000,0x1ceb7bd800000000000000000]
private def quoData : Array Nat := #[0x38b038d051402c104e90130031804b204cc043402ab0579055503c704370422049702a2061b03b5062105a205a50665042004030521041a008405fc0751036705ce0482,0x34d01cd03f8048f05a003c002ee01260474058f02b9049b0309053c044a05a1025b0445036e0373015902c3040a0328033b04810448045e060c0492045202ad031a04eb,0x331036101b101eb03e80237052203eb03aa0266047804ab02500422019302360447033701fa049501df05790369037e02850196040903d3037b02fb0190030c027e045f,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 9 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 9 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 9 (row i)) nn res quo word words_read
    (fun i => raw_fit 9 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M9R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M9R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0x8b884372b70000000000000000000000000,0x1cd11bd80100000000000000000000000000000000000,0x37138492f4000000000000000000000000000000000000000000000,0x8b884371ae0000000000000000000000000000000000000000000000000000000,0x210b64e2b700000000000000000000000000000000000000000000000000000000000000000,0x210b64e001000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 9 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 9 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 9 (row i)) nn res quo word words_read
    (fun i => raw_fit 9 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M9R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M9R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x45c547b02c869ff6cf04355533ace59f7694423e36f0ea13d39c2dcf5b3d2f40cf5c3745f5fa242b19400,0xac2fc56cc84ca1e6325508cf1312f61ea2ae8e223326df9b0f0827713e0caa929c834b77c56c07a737403,0x53b40900e2713ee3c4d2583799f9cf2831d95f0230b4c82aa3d00b15b0a2c3493e7f3e310b676040070f7,0xa2c1b1c86e30802dae759acfdbcb3f6aea7b96f82f21f162361e2922626151d4edfb2c82a9035ac8c00c3,0x2800000000ca8000000000000000d2000000000000000000000000000000000000027e0000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b486c2b30e693d9554bec56c54974a11f1b2ca3620594]
private def quoData : Array Nat := #[0x53011800f0009600ca00ae018d00cf00f9007a01980175010f013900a500ac01930081004d01b7008901ec0194014100710117017600fb001f011100c800e90176016e,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2400410064002f007e002b0003004300570089001700790047004e0048005e006a00470063003c0050004d006c00610014003d008e00650040007b007c000c00450063,0x2d001b000d0009005d000200430017000d0033002f001700170049001a0035005700260058003d00130034003300030018001f005600040011003200510005003d004d,0x0,0x10000000000000000000000000000000000000000000100000000000000010000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 9 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 9 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 9 (row i)) nn res quo word words_read
    (fun i => raw_fit 9 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M9R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M9R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0xa0000000032a000000000000000000000000000000000000000000000000000027e00000002d400000,0x73dd8d8ea733e8d625880ca58b1a1579e9c370efda7da766d9498aaf019d15dacd25dff8072fb5a761ba1,0xb7612942c4957cedc3268f730725b90bf97743539df3ef496239b0a653b8e3cd77ca923a6ae5c23f5e746,0xd79e4ccba0c16da96235c6561f677cbb7c06890e48c1397104aeb3d54053ea755b54ab575ea9cf378311e,0x2800000000ca8000000000361000000000000000000000000000072000000000000000000000000000000,0x95f6049c3b8aeb30df7d088d2ecec7b5c259fe9dda9a22e8ffb4a2fee726c649fe4a023d9e0fa6a5202ad]
private def quoData : Array Nat := #[0x0,0x168016d009c01200104011c016e016401fe00c402050224015700de011e014f014b016c00b90176017b01db014d0202011c006d020b01b501a201ff00bb006d00720123,0xc002a0019002d0014001f002b00360024002a00000020001c003a0005001300150004002a0035000d0005000d002000170037000d000e001100050031001f001b002d,0x0,0x0,0x1b2007c005a008801d800520189017300df0124005d00d4003201900048008b0092013a015300b700620115004e0074017300380011010601ad002d008601a500830142]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 9 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 9 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 9 (row i)) nn res quo word words_read
    (fun i => raw_fit 9 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M9R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M9Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0x2b400036b00008a0000131000049c00024400007680002a600007e80003de0000eac0002a100009b4000353000014400006200009e400032c00006e40002db000042400030800008940001d10000df0000399000005c0001900000a400000a800008cc0003c1000047800036c,0xb800037b00008080001ee0000ea800022b000023400001e00008f0000052000080c0003a7000099c0000d500008b0000399000055000006300001280003cd00005c400031b00003840000e100004c800011d0000dbc0002990000b180000bb0000ca400002400005e000013b,0x8240001a300005ac0001cf00007f80002550000b380000510000f1800028c0000ec80001c30000770000164000058400019400002dc0003ab00006500001f90000034000309000015400027a00006ac00019a0000adc0001210000c8400024300006480000aa00007b8000011,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e840002fb00004b4000331,0xb6000044400013800004900000000000000000000,0x1cc0002b70000bd8000000000000000000000000000000000000000000000,0x8b800008400003700002b700000000000000000000000000000000000000000000000000000000000000000,0x1cc0001110000bd80000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x37000013800004900002f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8b800008400003700001ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2100000b600004e00002b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2100000b600004e0000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x45c00005400007b000002c00008680001ff00006cc000304000035400015300003ac0000e500009f4000369000044000023e000036c00030e0000a100003d300009c00002dc0000f5800033d00002f400000c0000f5c000037000045c00035f0000a2400002b0000194000000,0xac00002fc000056c0000c800004c800021e0000630000255000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c00020c0000aa80001290000c8000034b000077c0000560000c040003a70000374000003,0x53800034000009000000e200007100003ee00003c40000d2000058000037900009f80001cf000028000031d000095c000302000030800034c00008280002a30000d000000b100005b00000a20000c340000930000e7c00033e00003100000b6000076000004000000700000f7,0xa2c00001b00001c800006e00003080000020000dac00027500009ac0000fd0000bc800033f00006ac0002a70000b940002f800002f000021f000016000023600001e00002920000260000261000051c00014e0000df800032c000082800029000003580002c80000c000000c3,0x28000000000000000000000000ca80000000000000000000000000000000000000000000d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e00000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800006c00002b000030e00006900003d900005540000be0000c540002c5000049400034a000011c00031b00002c80002360000204000194,0xa00000000000000000000000032a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e000000000000000000000002d40000000000000,0x73c0001d80000d8c0002a7000033c00028d000062400018800000c80002580000b18000215000079c00029c00003700000ef0000da40003da00007640002d900004980000aa0000f0000019d000015c0001ac0000d240001df0000f800000720000fb40001a700006180003a1,0xb7400021200009400002c400009540003ce0000dc000032600008f400033000007240001b900000bc000397000074000035300009dc00033e0000f48000162000039800030a00006500003b80000e3c0000d700007c800029200003a40002ae00005c000023f00005e4000346,0xd780001e40000cc80003a00000c140002da00009600002350000c640001610000f6400037c0000bb40003c0000068800010e000048c00001300009700001040000ae800033d00005400000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0x28000000000000000000000000ca800000000000000000000000000000361000000000000000000000000000000000000000000000000000000000000000000000000000072000000000000000000000000000000000000000000000000000000000000000000000000000000,0x95c000360000049c00003b00008ac0002b300000dc00037d00000880000d20000ecc0002c70000b5c00002500009fc00029d0000da80001a200002e80000ff0000b4800022f0000ee40003260000c6400009f0000e4800020200003d80001e00000fa40002a500002000002ad]
def rd : Array Nat := #[0x2b1e4ef4004d2392fc00e1556224008040000000000000000000000000000000000000000000000000001,0x60a0e77c004b2aa98c006a05eb44005ec0000000000000000000000000000000000000000000000000400,0xd594d9e400cc83ced400ab69acb000f240000000000000000000000000000000000000000000000100000,0x3bc68024006c2006c00092e17318008cc0000000000000000000000000000000000000000000040000000,0x9052fec000b45013e800e6c1e22c00e880000000000000000000000000000000000000000010000000000,0x100114800092b86a080095025718003f00000000000000000000000000000000000000004000000000000,0x5d0514a400d7a9b240005d81043c001800000000000000000000000000000000000001000000000000000,0xe0fc7efc0050c1f6a0009884ada800c700000000000000000000000000000000000400000000000000000,0xd7bd4a7c0010571a4000a6b6ea18006b00000000000000000000000000000000100000000000000000000,0x139a16e80028fed05c00cc1a2e98005600000000000000000000000000000040000000000000000000000,0x3495c6440044d2883c0002cc7ee000ea80000000000000000000000000010000000000000000000000000,0xcddcc92400122227b000ea046720003b40000000000000000000000004000000000000000000000000000,0xf3c0000000f0c00000000027c000000000000000000000000000001000000000000000000000000000000,0x29c007700056cedf64002079293c00a3c0000000000000000000400000000000000000000000000000000,0x96da4fa400408d4a4000564c3264002d80000000000000000100000000000000000000000000000000000,0x9795eb3800eff8d22c00a3351a1400d2c0000000000000040000000000000000000000000000000000000,0x880d398000e83dd1000a389e890005880000000000010000000000000000000000000000000000000000,0xf47ca9c00da951060000ae2b16000b580000000004000000000000000000000000000000000000000000,0x482c01a80098b6ca2800298d86f4001600000001000000000000000000000000000000000000000000000,0x9de657dc00cd89bc74007aa2f434004a80000400000000000000000000000000000000000000000000000,0xb346f1c00afb38e780093035784009e80100000000000000000000000000000000000000000000000000,0x10c05aa4010000000000000000000000000000000000000000000000000000000,0x855db8380100000000000000000000000000000000000000000000000000000000000000000,0x210b64e001000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x708e6a43db7ed6c7e6ba691d5886316eaaaf61783eaceee0c56226b358d0,0x2128c062176c33b0a4eac02bce2b5eb7f8c08b3eaf61a97068819c428826,0xb74c1041adc609911c475a282d348944cb8948483bec2461a100a038b9a0,0x679f9f0ca47c7783ee4b5e40bc5916955ff83cb5d194a08eab39288998c1,0x23a019fbd759b04236bf51b788d3df924f23939e4b354a0043bea9a3091d,0x3c9461e6ef48fcf4269a56db6c4a07faf626dc1d0f29d4f36ec9df09a5,0xe5588dd7f4fc516cdb3246a7f9f72577cbf901dd1fa1544d23170e77668,0xce5c425baa66a3f6a02d0b536fce5630ea0a46002e2160c421e80059a61,0xbb7584a58118f7cdf74d3ed0124e2f9bc022c4c9d518129e022b4f6c59c6,0xcba639cb51e07b8c834028d395c03421dbe8d21bd4887c3f8babbcad6c9c,0xfab98cdf3a5a1ca9605300e793a86c5509050db56da4ce86ec8a1cf711b3,0x9fd42770fc15122f2f7752136c778e2a30b6b986b1c03886600cedc4587b,0x1a00000000000000000000000000000000000000000000000000000000,0x948ad4d08668e74574e1e92211c8e6930678556ff68b0e150c9a1a8b5c01,0x5f9f3b7f8816511acc55dc26ab6371abd6f2cc687f65df082c9fddbf45a9,0x7a48b53759b15b19011826ed8addabb326055b2e5c21484e6e11754058db,0xddc6fec1737a753d5671370cb82949775fb567a5ac5962df09398f9a852f,0xa9af33cd18c9d2c3d2c2ed648a8d365acd0aeb1e05e6e19914efc24ac2fc,0x6b7842bb6299bb9cd58f5a178c2a4857de522b19f2aa2e72e10adaabd8aa,0xc3f74528475c4ba9faf342a961f56027622f4060bbe262b79338682b85e7,0xc54c8936b6bff7d5783cd356661caa845253278084aba7289886f0566bf0,0x3b40000000000000000000000,0xf10000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M9Norm

namespace RectangularH3.BandCoordinate1522.M9Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M9Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0xd900f080e5b0ba10cf910ff0f8d0fc90df90cfa102610af0bd311160bf30f890bc20ee00e390e310b7511840c810eae10720c6413d30e200a940dd50f050e22082e0ac1,0xacd0bc90b4406e40b100f2b0c5a0e4908ee0c010ab90cf509950fae0cba0fa808380eff0e0e0daf08f20dbb0a7b0cca0bc807c611f30df6095a09db0d180c6f06c906fc,0xa580e2f0ac107900a430e2c093c0ace08990b600e3e0e7008e50bae0b210c750a2e0e910b180d9d08f10c800a7a0cff0c1d07da10f50d930bba07b70ee30b03066e0957,0xb9e0d530c1909e60c820ed20c0a0ba40b2e099e0e390f7c0b360cb00a8d0b6409230afc0c800c5708370f0108ea09f60c4c09850f3f0cf80b650aa10e9c0e3907cb0759,0xd100f950fe30b670e2213870f9c0f730dc80f890eff10410d1a14da0da512240b0110b810590f620d5712510dee0f4a11270b6713e50e9d0a920dc510220ec1081b0a8a,0xb3d102b0d580bea0e520ddb0bcb0dc70b770d170e2d10da0bf30ee30bce10400c120c8f0b12105c08bc10aa0a8e0a1b0e060c9411760fa80c63091d0f400d5208590b76]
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
    M9R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M9Norm.T0

namespace RectangularH3.BandCoordinate1522.M9Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M9Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xbed0f8c0dd90a350dae103f0e0d0ecc0d7f0dbe0f7b10790b72109f0b5b0d7f09cf1043105f11070b6f11ae0b680e310f500b0b12460d260bc20bc30f3c0c4c073e07f7,0xb270f020c7a09db0b4b0e620c5a0bd109730c920de20d8d09bb0eaa09a20d420aa50cdf09e20f3509f30ed00a270ab10dfc0b100fb2106809b50ad10bda0df207160a22,0x9960ef60b4f08790d970e090a670ac1094e0a550cfa0caf0b400afb08790d120ac70a350a350d3009f60fa30a970aad0cef08c70ddc0db708650cbf0cbe0c3d059308d2,0xe45141f10c50f0a10a914b30f7f0f3d0f9a0e5b134413ad0f7610700d5412410fea0fb00f57100b0ba314400e130d3c12680e861525125e0e780f3f13e4112409990e52,0xd0112270e6c0c3a0fcd11e30a8f0e250c9f0ec4111e10a60d590ed90b8e0f820da70cc30d150cbf0d2811bd0d4a0ca2128d0d7a12680ea00a480ba310ea0eec07340ce5,0xc220dfc0b5408ca0cb60dda0dc10e2e0a7e09650dfe0d7d0b7f0d340ab80e5609d30ce60d050ee3091b10bd0a350bb40e110a08122d0d4a09720f060da20bfa064f0661]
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
    M9R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M9Norm.T6

namespace RectangularH3.BandCoordinate1522.M9Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M9Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x41000000000000014d0000000000000000016400000000000000000000000000000000000000000000002f000000000000000000000000000000000000000000000000,0x95f0cf70ae008290a2e0c6809790a600b8208490daa0f5a0ba10bac0b180e4909ce0ae709e00bf6094d0da709ed09190be20a2511cf0d68098309a00d410b680787087f,0xf9413da11120d9a11eb12fd0fd91244107c0ed012ad153e0fe514410fd5146d0d9910a410e614000e5d17de0e7010a814a10f4118ba124a0ce60f4312b0110f0aad0c1c,0xd170f2c0d6f0a700b73114c0d060da40a850cdd0f210d550a290f7a0b6d0f7f0b3810630e3d0e1e09eb0f050b5d0de50eed0a0d122b0ead0b240c060e810caa06d009c3,0xc9c11290df20b9e0d4110f50c180e500b01090e102e106a0de30e630bb610270cbe0b340c8a0e2a0b9f11490c3d0b780fd20b6311010f7c0ad50d1e108b0fe1075f0aa7,0xbf612050f330a6b0da10f840d9710350d340eae112214df0f6012540edd121d0dfb0ebe0bdb10900ca212320f270d81109d0bdd123910780d1e0b71133410ec09320e02]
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
    M9R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M9Norm.T12

namespace RectangularH3.BandCoordinate1522.M9Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M9Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0xcbe10470d120ab80f3d11d20ceb0da70a010d1c0e040e820b210ed90c2411950c0d0f360f1a108c0a32115e0b9a0e8a0e880b23144c11990bbc0d220f700e3a075409f0,0x9bc0f2d0bb008cb0e1f0db60b1b0b7c0c140cc70fee0f3c0bec0b9d09590cd00adf0c490a1e0dc10b060f250b2e0ae50d46096f0fa00cda0ad90c2a0eb60a32063f0923,0xe7b12e60fdd0cb70da413b70ec211080ed70f5914d013eb0ff5130e0e2112120f2e11de0ea710690c4b142e0ee7104112d70ec213ca11b50ea70c50127113c90ab40ef6,0x83001f003300650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1f002b004a00a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M9R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M9Norm.T18

namespace RectangularH3.BandCoordinate1522.M9Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 9 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M9R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M9R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M9R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M9R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M9R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M9R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M9R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M9R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M9Norm


namespace RectangularH3.BandCoordinate1522.M9Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 4)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 4) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 4) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 4) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 4) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M9Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M9Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark9_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 9) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 9 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark9_arm_containment1552
end RectangularH3.BandCoordinate1522
