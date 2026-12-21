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
namespace M7R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0xb31f633ee54d42602d4ce2a151b0ecb4c4a757ea926cba110abe68052272ca7886c99617b7f0c272482e3,0xce3934293e7c24b7df282f395b89082de3977bfbfa6bbed2d9e0ace0be68b7c965c974e9242df59db63c,0x913cc0894680d508da9e0e420acac6e391061d3515b4224aa01ff1d231fd0e1f34b122f4982eaeb64e3db,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe863c681e1,0x3e8613aef140000000,0x86b01f5800000000000000000]
private def quoData : Array Nat := #[0x48003b604d8038106ba010504960435048d04bb03cb04ab05a0050b043504ef061202ca078b040f0574069d0610059b0440047e0672039300e9065f08a003230732052a,0x252024e02cf041d03da02f202d9024f0386047b014f036902ba04ae029c03c5020a0287032c03580103020202ac02a00248044d02df030003fe02b103d2024f0286040d,0x1a602da01c0013a02c601e1046002c702a601b0040103f601fb0392014d01b00405022b01140482013404ba037102d3017f01ec03a402d801c5026d015c028102bc0407,0x100000001,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 7 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 7 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 7 (row i)) nn res quo word words_read
    (fun i => raw_fit 7 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M7R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M7R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0x4a0fb78b010000000000000000000000000,0x86984f580100000000000000000000000000000000000,0x78baef15fc000000000000000000000000000000000000000000000,0x4a0fb788a30000000000000000000000000000000000000000000000000000000,0x3efe8ebb0100000000000000000000000000000000000000000000000000000000000000000,0x3efe8eb801000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 7 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 7 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 7 (row i)) nn res quo word words_read
    (fun i => raw_fit 7 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M7R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M7R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0xb3554b516908f6deed2c7dd450a45893244c1d3d073ef0f5ff0c83a953ede5fbe3507c1fd0dbfacf359a0,0xac2fc56cc84ca1e6334008cf1312f61ea2ae8e223326df9b0f0827713ea0aaa24c834b77c56c07a737403,0x8f46e4f4a1606093c78f0f0e9c17102705e827b9dbbaf7bb513532799ecce2b3a262d1303e6eabd76984b,0x6686e0427bbc4c30d11b4f7bcd8f27c0071e4dbb2a3d37f2bb9664cad95f18d1561dd46f589db72835918,0x2f400000000900000000000000006100000000000000000000000000000000000003500000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b4b4b2b30e693d9554bec56c54974a4671b2ca364d194]
private def quoData : Array Nat := #[0xc7022c01f40153019d0151030d01a6020500f9032102dc02440268015f0167031000fb00be0345013403e60328029f0105023c02dc0200003d023301b801e1030402bc,0x0,0x21b015a01d702d10417018b001f00ff0254041500e702b802d60330032f03f802d402ed020e014700ee03a30329022e00fc029e046e03cd03c4038002a8002d0162027b,0x7600460022001700f1000500b0003d00230084007b003d003c00bf0044008b00e2006300e4009f0031008800840009003f005100e1000c002d008300d1000e00a000c7,0x0,0x10000000000000000000000000000000000000000000100000000000000010000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 7 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 7 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 7 (row i)) nn res quo word words_read
    (fun i => raw_fit 7 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M7R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M7R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0xbd00000000240000000000000000000000000000000000000000000000000000350000000038700000,0xa79b92240d350a63a1126bbb8f4a2daab72e877bdfbb62409a40e72efe967d8ee2a6fe53553a6ce2f83de,0xa914c5fcde0b1cbee172d7a0e445235ea2d9c2f92a785951dc2ab4bc9045ac65c2888454c120c20bf6e74,0xd79e4ccba0c16da96235c6561c377c9f3c06890e48c1397104aeb3d79053ea755b54ab575ea9cf378311e,0x2f40000000090000000000295000000000000000000000000000106000000000000000000000000000000,0xd9298d758aed7e873badf1af9661c9c4ec4b85d47d6e4424841d0f9c719355e27681e76ec420bef3bd8aa]
private def quoData : Array Nat := #[0x0,0x36a03db03df02a103c804a804160388063c039406ea0782030c04f0043d058103b605020332061204b103e8046f06dc05b201c4069f052c050706a1043302320196049c,0xca02be01a002ec014f020d02d00380025902bf0002021401c503bf0053013f0157004902c0036500d5005e00d002120179038200d800ef0113005c032a01fe01b702e9,0x0,0x0,0x544016c035303da0697028805de02eb044704d701a803b701850490022f030801170418048b02c4014202170264018103d1034d00540339066d0216031505e9040205a2]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 7 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 7 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 7 (row i)) nn res quo word words_read
    (fun i => raw_fit 7 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M7R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M7Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0xb300001f6000033c0002e500004d4000026000002c00014c0000e2800021500001b00000ec0000b4c00004a00007540003ea00009240002cb0000a1000010a0000be400028000005200002720000ca400038800006c8000196000017800037f00000c000027200004800002e3,0xcc00023900003400002930000e7c0000240000b7c0001f2000082c00033900005b8000090000082c0001e300009740003bf0000bf800026b0000bec00012d00009e00000ac0000e080003e600008b40003c9000065c00009700004e800012400002dc0003590000db400023c,0x9100003cc0000088000146000080c00015000008d800029e00000e40000200000ac80002c60000e38000110000061c000135000015800034200002480002a000001fc00031d00002300001fd00000e00001f300004b00001220000f480001820000eac0002b600004e00003db,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e8400023c00006800001e1,0x3e800006100003ae0000f140000000000000000000,0x8680003010000f58000000000000000000000000000000000000000000000,0x4a00000fb000078800030100000000000000000000000000000000000000000000000000000000000000000,0x8680001840000f580000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x7880003ae0000f140001fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4a00000fb00007880000a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3ec0003e80000eb80003010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3ec0003e80000eb8000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xb340001540000b50000169000008c00036d0000eec00012c00007dc00014500000a400005800009300002440000c1c00013d00000700003ef00000f40001ff00000c800003a00009500003ed0000e5c0003be000035000007c00001fc00010d0000bf80002cf00003580001a0,0xac00002fc000056c0000c800004c800021e0000630000340000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0002a00000aa80002240000c8000034b000077c0000560000c040003a70000374000003,0x8f400006e00004f40000a1000060400020900003c400038f00000f00000e90000c14000310000027000005e00008240003b90000db80003af00007b80003510000350000327000099c0002cc0000e2800033a00002600002d100003000003e60000ea80003d7000069800004b,0x66800006e000004000027b0000bc40000c300000d000011b00004f40003bc0000d8c0003270000c000000710000e4c0001bb00002a00003d300007f00002bb000096400024c0000ad800015f000018c000115000061c0001d400006f40001890000db40003280000358000118,0x2f4000000000000000000000000900000000000000000000000000000000000000000000610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035000000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800034b00002b000030e00006900003d900005540000be0000c540002c5000049400034a000046400031b00002c800023600004d0000194,0xbd0000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000350000000000000000000000003870000000000000,0xa780001b9000022400000d00003500000a600003a000011200006b80003b80000f4800022d0000aa80003720000e8400037b0000df80003b6000024000009a000040c0002720000efc00029600007d80000ee00002a40002fe00005340001530000a6c0000e20000f800003de,0xa9000014c00005fc0000de00000b00001cb0000ee00001720000d7800020e000044400012300005e800022d00009c00002f900002a400038500009500001dc00002a800034b0000c900000450000ac400025c0000288000084000054c00001200000c000020b0000f6c000274,0xd780001e40000cc80003a00000c140002da00009600002350000c640001610000c3400037c00009f00003c0000068800010e000048c00001300009700001040000ae800033d00007900000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0x2f40000000000000000000000009000000000000000000000000000000295000000000000000000000000000000000000000000000000000000000000000000000000000106000000000000000000000000000000000000000000000000000000000000000000000000000000,0xd900002980000d7400018a0000ed40003e800007380003ad0000f180002f900006600001c90000c4c0002c40000b840001d400007d40002e4000042400008400001d00000f90000c70000193000055c00022700006800001e700006ec00004200000bc0002f30000bd80000aa]
def rd : Array Nat := #[0x8a4a58cc0092030748008cbee7c800af00000000000000000000000000000000000000000000000000001,0x87225600009bee073c00f181ff3800b340000000000000000000000000000000000000000000000000400,0x3f4dbb040081f9d4740088c0c6c0002440000000000000000000000000000000000000000000000100000,0x987d1b8c00ba1f45e80001a1af80009800000000000000000000000000000000000000000000040000000,0x7c4c2dd400986b689c008d4359b000e640000000000000000000000000000000000000000010000000000,0x30528808005e31d10c00cee4d2b800cd40000000000000000000000000000000000000004000000000000,0x66906f2c002ff5367800aedfa0d800e140000000000000000000000000000000000001000000000000000,0x998fbd2c007f663e9c003a6ab2b4005480000000000000000000000000000000000400000000000000000,0x231371ec00904f5c1800d096e88400ea00000000000000000000000000000000100000000000000000000,0x5942e080002f3113c00ea5fb85c006340000000000000000000000000000040000000000000000000000,0x42ed9a78008bfed2200057cfe2d400d100000000000000000000000000010000000000000000000000000,0xc9dba444005c821fb8001010509c00afc0000000000000000000000004000000000000000000000000000,0x184000000088c0000000001ae000000000000000000000000000001000000000000000000000000000000,0xc4e52be000cd8a8cfc0056350d20007f00000000000000000000400000000000000000000000000000000,0x78ef030007ab82be0002da649d000c500000000000000000100000000000000000000000000000000000,0x6101d948005aa23f48001b813738009840000000000000040000000000000000000000000000000000000,0xa33774fc00e168d47000e311d02400b080000000000010000000000000000000000000000000000000000,0xbd468dfc0081eaa6ec00f94bee40004400000000004000000000000000000000000000000000000000000,0xcc75413800b6dbd2a800ce2a02f4000cc0000001000000000000000000000000000000000000000000000,0x7259365800159e29640022d4450400ad00000400000000000000000000000000000000000000000000000,0x3a14220400eaa9750800030f4a64002980100000000000000000000000000000000000000000000000000,0x22956198010000000000000000000000000000000000000000000000000000000,0x3dca45100100000000000000000000000000000000000000000000000000000000000000000,0x3efe8eb801000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0xd1a6a9c3a77c0b3fbca64c9055287a70d6b483c4d41edbf190353cc8064f,0xab27bd338e192f6bc30e86721a69dc3a95a24dc819f99dd21735f1161160,0xcbd2f12512de37ce23df0b3c6df4b170320f23b0cf2d79fcdc1fb57eb046,0x5f42871f59276d82c141849c72f8b7158f8da7732067e95e50f4b4c3dac7,0x3d61722cb8d2b98fbcdc72b71049d1230f9cd43e3a9d60c7505c1457847b,0x14de3a166a48324d647f0bd32eb79be376d598e45e1ba3d6a9d13d3339f2,0x390a4df3171bec61c4fa7f9757ab890e0641e476980d933a14430e99b905,0x9acd99c58adaf1739120c755975913c3d408be222fe119f95c869e91fe07,0x1a99ce58fd531ef50ba4134f6eefedc7e962c9c7f24fb0549fb158e0be8e,0x2bbcd666529d6c1cce392e59e01dc1f8b2ec26dd84a38f9204351622a286,0xf335e0e07ab56f730ecf63750a4e58def501e39e7b35971a3a16210a0b50,0xc39e1ec51cba526e076a12148b1b132905944925aa838c86b10e76abbb62,0x33c0000000000000000000000000000000000000000000000000000000,0x644f3f8ebc091a7ade86554d04feba9ae5cfa7a74de3d9c690d6bd620e58,0xdfb44745b7f9d6499850a8e7b8ba21ca82584723fe29a86602f6b32ea37,0x516ef8a86ca0f3a8a5400edd2645a19b9de668259a0aeb1e21079690192c,0xebb56c8b97d397b44cffbdc05d82d96c187b14828621d47cd4066597e15b,0xf07266e7b224f0ccd65ef2473510c1e8dfa9e3571b7c60783bf8bedb9d10,0x794d63fa399b9c33fe2f4ef8b2dd124acf7538e37f1cde096e835656a2fc,0x771e9ea5c80de57d19be241af6b52c5897d28a01ec441187ad6df0be1b7c,0x277aca9927a4dd29621ed043aa3aef5ebcfe263b6b9046cf6d93975f91b1,0x2080000000000000000000000,0xce0000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M7Norm

namespace RectangularH3.BandCoordinate1522.M7Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M7Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0x11ce12e80cd70d370ded0cd70e78105d0fbc0e140e650e4312f51085129513040e5a15890ef10cec0a5713da10500d1011b214360cc80e4c0be00d260d69134c0f620e89,0x128d11350dc30d6f0e130f3a0f9111fe0e860d790e73102310e60f0a124011dd0bf915160dd20f400a8614b311290f971401162f0e3a11180bf110681136181b0e330c03,0xfe512ed0c1209ef0e310e4c0f3013580bc50da7103a0ed31014104113ba142c10c616870ef40e16083311b710ab11b91121133a0be512990b540f510f3216730f1b0c82,0xce70de609ef0b420a210a390b090e5b0eb80b1a0c520ed0114e0e04110e10660a6e0fd90b6a0a8d0a3611300f020b080f99112909a00d3d09ad0c730f8612ed0bd90c58,0xbc70c5608910907098408d909680bf90a520bfc0dd20bb40c7509540c4a0e950d21118a08510b0708120eef0e800c880dca0de405dd117c08140ea60f82116b0b1d0a69,0x116215af0fb40cb40a990fbc1101123f0dcf0a3f0bcc0f9610cb0e75106910160bb213470d800e3b097213bd0e380e29139313e80adb110f0b450db5133016260bef0d88]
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
    M7R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M7Norm.T0

namespace RectangularH3.BandCoordinate1522.M7Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M7Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xd620b2c0a980ae309fa0b6b0d140bf80c600b1709e60b8d0c990c480ec30d22094010350d7b0a8808570d1f0dc50bea0fbc10c4095c0bcc08180a840e3c13290b61094d,0xf9110280c8f0ab70b7f0b800a5f0e2c0d9c0ded0e430f2c10970e9412200fc40b7b11640b510a6f09ac10590fa80c5c0f5a101b0b1f0f1409750b740f7e13160c8b0bd1,0xf8a10c30f090b1908c50df00d7f0ee90c5c097609310d6d0e540eaa0ffe0db40ae20fc90ea40aba086f0f430bd30c2c1158109d096d0bcd078e0cab0f191249096d0a14,0xd9c0ee30bc6091e08350a980b9d0bb70bc20bb70b1f09bb0d0e0b910d270e6c0afd0fc1095d092308080eef0c6b0a910f63102d09a80d3006de0d680b060ecc0a450ab7,0x1128114c0d460a280d550e970d9711a80c800fc40c630cce10870edf149513630e1215650d5c0be6090c0f77109312a5103612760aed115309e00f970f7d154e0d210bc3,0x143813ae0e810f0e0f250e2f0f4f1143108d0f1e0f2f0f44133110fa12fc13930fb617450fef0e180afd131c107d10fa15a318340f7411960c9a12c2119016d00fbe0f8b]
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
    M7R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M7Norm.T6

namespace RectangularH3.BandCoordinate1522.M7Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M7Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x9b000000000000001d0000000000000000021e0000000000000000000000000000000000000000000000d7000000000000000000000000000000000000000000000000,0x10a412e30f630e100bdf0eac0f5510b8107d0b030d830ff9134f10d111c710230ab611730c580c700ae0132b0efe0c0412d9145e0bd60d920aff0f28116f142d0bfe0d35,0xc6c0bb907dd0789070c0abc0b510ba7084609ae083a096e0af5096f0c210b1507ad0e6a08a5095805f20c3a09ad0d150daa0ecf09840c3c07b70b220de00e86079d09a2,0xc2a0c2b098e06e6076509ae08c20a75080708f609ad093f0935088e09a509eb09430cfa089f07fd05410baa08dd08ca0c7a0ccb08c90d6406980aca0b4e0df307f5079a,0x13ff11790dde0c940e710fb41075108a10a612bd0fc50f9a11bd10c1148e11180bf716b50f670cfa09bd121f1260100f114312e30ccf0e580bea0a4d0f7b159210530de0,0x1145168110670f39102b0e5c0fe912f311f910f00f9911a315f7118b14e613430d2315240dc10dff0cb5159514370e99107813020a430ea20c7a0c3e0fa317fd0ff10ec8]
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
    M7R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M7Norm.T12

namespace RectangularH3.BandCoordinate1522.M7Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M7Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0xd6a0caa0a34099909de09d50a090db70cce0c1b0bcc0c880ddc0b210ec510b80d8111b70c350a2a09180f550f3f0ce110ca11f90a430d1e07af0dc10d4f114d0c800b48,0x101c12690d350f010e430c490e1710a10f520c490c680e1c116d0e550fe912210ed812f710ce0c920b9612470e650d05123714680b05107a0b351162101e15fa0d650d18,0xf2d10ab0c570dce0de40dd6100810610ee7112a0e8c0edf11ca0ffd137d11b30d1913600e7e0c600b86110910cb0f0f11e5136a0bec10210a910f1a129914af0d710d24,0x260020003e00150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3300cc00c0009d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M7R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M7Norm.T18

namespace RectangularH3.BandCoordinate1522.M7Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 7 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M7R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M7R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M7R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M7R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M7R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M7R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M7R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M7R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M7Norm


namespace RectangularH3.BandCoordinate1522.M7Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 2)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 2) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 2) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 2) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 2) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M7Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M7Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark7_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 7) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 7 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark7_arm_containment1552
end RectangularH3.BandCoordinate1522
