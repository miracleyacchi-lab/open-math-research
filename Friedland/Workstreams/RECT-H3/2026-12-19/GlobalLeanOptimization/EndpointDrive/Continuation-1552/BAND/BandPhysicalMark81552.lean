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
namespace M8R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0x2ed8f54480ca27aecc4758d7868b463007dca3ee83293df6929dfbb46d6228bc008ba9c3073a734030836,0xd999ef9c9b8f85802541a04e6e2584815b22175d9b9d1899ca6505e925e7840163fc05ae06d5027b3b8b8,0x46fd31c7d48d5e6d68be514cf0ca0a592ec3bce69f34e98cac968a11c0303df8bf8f010e87c09402e0d8d,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe86f36f33d,0xae6838f4c00000000,0x6bf5369800000000000000000]
private def quoData : Array Nat := #[0x34d02eb03c901cc03fc00eb030c045903e8034f025a04e3047e039303fd03b603e502c3052c03e8056404fd04e60558040303810451037b0072050c05e00332048b0462,0x3e502ee05c305eb06be055b050e026a063d071c0395065c037f071904be0695029e04e0051905920226023104c5046604a6063b047d04cb0717054e064a047a0499070f,0x49d0384016d026904d30247056f04cd045002f9045d04da0257046701a90282040a040a02d80420025905aa02ed03c1037a010503de047505030321019f037401f3044c,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 8 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 8 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 8 (row i)) nn res quo word words_read
    (fun i => raw_fit 8 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M8R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M8R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0xd07338b7530000000000000000000000000,0x6bda06980100000000000000000000000000000000000,0x8b78f4c21f000000000000000000000000000000000000000000000,0xd07338b67f0000000000000000000000000000000000000000000000000000000,0xcccaee3f5300000000000000000000000000000000000000000000000000000000000000000,0xcccaee3c01000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 8 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 8 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 8 (row i)) nn res quo word words_read
    (fun i => raw_fit 8 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M8R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M8R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0xac152244986907de197b9ad892608ede06546da2416d2f081bed37b187a87fcffac213346be0c23ee3a48,0xac2fc56cc84ca1e6313c08cf1312f61ea2ae8e223326df9b0f0827713d7daa95bc834b77c56c07a737403,0x3885f88c7785d6dfba6ed25dfd35da363b0911d3bb6c7346c8b40c0b4c766e99f63ceccff6ef6e6d8ba92,0xc7138f549670398e5afe32959bc75aa8a2fc39e6b2e2d1e026b2bdd4ae8713d10904bef6c45a325c20917,0x4500000000844000000000000002bc00000000000000000000000000000000000003bb0000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b4a4a2b30e693d9554bec56c54974a6131b2ca36d8194]
private def quoData : Array Nat := #[0x2f00e500b70062009f0094014900a400be00600154013700c50105007900830154006d002a017e005b0187014900f3004600d9013a00c5001a00d4008b00b30120013b,0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000,0xca00670085010f01650089000a004000c1015d005100d6010201220126016d00eb010b009d006200300154010d00ac005c00f1017f01560169012800cd000b006800ca,0x14000c00050004002a0000001e000a000600170015000a000a0021000c0018002700110028001c0008001700170001000b000e002700020007001700250002001c0023,0x0,0x10000000000000000000000000000000000000000000100000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 8 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 8 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 8 (row i)) nn res quo word words_read
    (fun i => raw_fit 8 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M8R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M8R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x114000000021100000000000000000000000000000000000000000000000000003bb00000001c200000,0x28921e042305c593a47cd2439ad5636a440034c108a7b561333bf80e406fe13570d4d5b997770c5c4c546,0x24d2c1f7c93c14f7e4da47f8111bca4ad6ef4233e3cfa5a48b09bdaa8e24d70f939b17c1bca584054dca6,0xd79e4ccba0c16da96235c65614bf7c39bc06890e48c1397104aeb3d30453ea755b54ab575ea9cf378311e,0x45000000008440000000000b70000000000000000000000000003d4000000000000000000000000000000,0x8aa8bde67237731ab81052b781cdde9e00f22fc3381ff1e25526f2acbf517a1c449feecdb40bdfc997f77]
private def quoData : Array Nat := #[0x0,0x154019501730123018201e4019901530280016902d002ee012601d20187021a018301f00126024701bc018501ab02a50207008e02b5020d0223029e018600ad008b01b6,0x4d010a009e011b007f00c70111015400e4010a000100c900ac016c001f00790082001c010b014a00510023004f00c9008f01550052005a00680022013300c200a7011b,0x1000000000000000000000000000000000000000100000000000000000000000000000000000000000000,0x0,0x23e009c0149018302c200fd026f015601bb01fc00ad0184009801f600db0136008101ba01e90125008900f600ef00a201aa01410022015e02aa00cc013a02780191024c]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 8 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 8 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 8 (row i)) nn res quo word words_read
    (fun i => raw_fit 8 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M8R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M8Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0x2ec00018f00005440000800000ca000027a0000ecc000047000058c0001780000688000346000030000007d0000ca00003ee00008300002930000df400029200009dc0003bb000046c00016200002880003c000000880003a90000c300000730000a700003400000308000036,0xd9800019e0000f9c00009b00008f800005800000240001410000a040000e60000e2400018400008140001b2000021400035d00009b80001d100008980001ca000065000005e00009240001e7000084000001600003fc0000050000ae000006d000050000027b00003b80000b8,0x46c0003d300001c40003d400008d40001e60000d680000be00005140000cf00000c800020a00005900002ec00003bc0000e600009f000034e000098c0000ac00009680000a100001c000003000003dc00038b0000f8c00030100000e800007c00000940000020000e0c00018d,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e840002f300006f000033d,0xae000068000038f00004c00000000000000000000,0x6bc0003530000698000000000000000000000000000000000000000000000,0xd0400033300008b400035300000000000000000000000000000000000000000000000000000000000000000,0x6bc0001a000006980000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8b400038f00004c000021f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xd0400033300008b400027f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xccc0000ae0000e3c0003530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xccc0000ae0000e3c000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xac00001520000244000098000069000007d0000e1800017b00009ac000189000026000008e0000de0000065000046c0001a200004140002d20000f0800001b0000ed000037b00001840003a800007fc0000ff0000ac000021300003440002be00000c000023e0000e38000248,0xac00002fc000056c0000c800004c800021e000063000013c000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c00017d0000aa800015b0000c8000034b000077c0000560000c040003a70000374000003,0x38800005f000088c000077000085c00016d0000fb800026e0000d240001df0000d340001da00003600003b000009100001d30000bb40002c700003440002c80000b400000c00000b4c00007600006e800019f000063c0000ec0000cfc00036e0000f6c00026d00008b8000292,0xc700001380000f5400009600007000003980000e580002fe00003280001590000bc400035a0000a8800022f0000c380001e60000b2c00022d00001e00000260000b280003dd00004ac000287000013c00011000009040000be0000f6c0000450000a3000025c0000208000117,0x450000000000000000000000008440000000000000000000000000000000000000000002bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bb00000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800024a00002b000030e00006900003d900005540000be0000c540002c5000049400034a000061000031b00002c80002360000d80000194,0x11400000000000000000000000211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bb000000000000000000000001c20000000000000,0x2880001210000e04000023000005c00005900003a400007c0000d240000390000ad400016300006a400004000000340000c1000008800027b000056000013300003bc0003800000e4000006f0000e1000035700000d40000d50000b98000177000070c00005c00004c4000146,0x24c00012c00001f40003c900003c000014f00007e40000da000047c00038100001180003ca00004ac00016e0000f400002330000e3c0000fa00005a400008b00000980003da0000a8c0002240000d700000f900003980003170000c180003ca000058400000500004dc0000a6,0xd780001e40000cc80003a00000c140002da00009600002350000c6400016100004bc00037c00003980003c0000068800010e000048c00001300009700001040000ae800033d00003040000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0x45000000000000000000000000844000000000000000000000000000000b70000000000000000000000000000000000000000000000000000000000000000000000000003d4000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8a800028b0000de400027200003740003310000ab8000010000052800037800001cc0001de00009e000000f000022c0003c300003800001ff00001e0000255000026c00032a0000cbc00035100007a00001c4000049c0003ee0000cd80003400000bdc0003c9000097c000377]
def rd : Array Nat := #[0xaa2215f000f9b23e500095d4c00400e0c0000000000000000000000000000000000000000000000000001,0xebd3ecf400121ff0e80071c54074000380000000000000000000000000000000000000000000000000400,0xc063765800917461ec00e1c7634c00d040000000000000000000000000000000000000000000000100000,0xdd920654000c7221d4008e794460009600000000000000000000000000000000000000000000040000000,0xef44244c009a4671980084176748002900000000000000000000000000000000000000000010000000000,0xa50239c00f8eaf3f0005538d6340009c0000000000000000000000000000000000000004000000000000,0x4b1c05000216ca0400073a876740035c0000000000000000000000000000000000001000000000000000,0x8e6d9374003c9b62f4005bc0b464002d40000000000000000000000000000000000400000000000000000,0x5465e1a800c6ac2c5000a9d6474000d840000000000000000000000000000000100000000000000000000,0xb000de800369c0bf000697ef668009100000000000000000000000000000040000000000000000000000,0x76b7c9e800f50200dc00a4e4070c00b140000000000000000000000000010000000000000000000000000,0x66fdcda400f7141d5c001b7594c4001600000000000000000000000004000000000000000000000000000,0x6600000000c380000000001be000000000000000000000000000001000000000000000000000000000000,0x9668c7ac00a75c6370001f94c43000cdc0000000000000000000400000000000000000000000000000000,0x2a7143cc00110f177000917da47c002600000000000000000100000000000000000000000000000000000,0x61ecef5c000a40a76000f688de0000a480000000000000040000000000000000000000000000000000000,0x24783f900082202ef4001c5092b00004c0000000000010000000000000000000000000000000000000000,0x2272de44001f7b11b4006042cd80009e80000000004000000000000000000000000000000000000000000,0xf19a0ee8008119ada000f1284f1c002940000001000000000000000000000000000000000000000000000,0x40528074000ab0e08c00dff3e0a8001840000400000000000000000000000000000000000000000000000,0xb789b90800537df4cc0039e1e528005100100000000000000000000000000000000000000000000000000,0x3ae8f6ec010000000000000000000000000000000000000000000000000000000,0x7370aa300100000000000000000000000000000000000000000000000000000000000000000,0xcccaee3c01000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x9f8c36c3649cbe885d6c27f059ea35c73c6ca9ab94e79e1c458410ce1ed0,0x550aa3a50869846e884fbf0a06b091207d0c74a4b4bebb74c57bfa1cca19,0x9d0c429b57ad7ba21b758378fe44b8fac670c306f8ed9a8d6c27644d9819,0xc416df0f0461716464cd18da5894a4939ede74c6733d701e77eae2465554,0xa9eb29005034921bd1f005f8a913e1e93efe415f4a2b980c3b22eb19fa40,0xb45f79388922d3b96893e2da6c5032b6f327c6d867663907ebb6ba96bc60,0xd75200983eb68e96f13854f61344bcefe0a6418c8b015912a7f31cd2ef71,0xde2b4e08d1b2343818c0b167d451fbd25d732ec4bd97feb3e303787b12b7,0x7c2597a372e4fa07917b9c6c43d57f9964617dc6b50b4860b1e13c3fa134,0x3479cccf95f07b264c44a737d57dc69d12c3713c59e5c24ec2594d3da397,0xcf0506b9b08858e7b8fb147376eb3f61ee18a610432b7210c27ea50b3cf5,0x2d5a6bd218c6303291006b2cc87a0f9e8b0b4a12414010153bb90c45c79e,0x3430000000000000000000000000000000000000000000000000000000,0x6931e2b324920e740d6f5e2e0f691273e0e9ac89ca7cdbefdd18ec489cea,0xbaefd4b595833c1e1a764e5b3869c36155ade74a26dae5eefe333899108e,0x6d8788840121a97b3a3a7844aefe9fda6dae66a21fa5b5a72c261afb9262,0x742b3ce446dbc0b8ccd83e6dabfe9b97ea44f12324306a9c367f26c4991b,0x8db1a8e2aa7802d81f5b326f117afbec1ca58c5c8bcd86828772289b016b,0x55c26cdfb49102f489b935d757826c582f2c455c51b00197117e8cccd6b4,0xc9eca5bd99a39db32493305de8ddb5d0269d5bada2d5427fbaf75e040c85,0x3a9ac3f02336ab691d79ef0127ebeaa537263e539e970e5cd73eb65264fc,0xf4c0000000000000000000000,0x16c0000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M8Norm

namespace RectangularH3.BandCoordinate1522.M8Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M8Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0xfd60feb13d10c430fcb0e2a14420d1f12010e630e0d13d40de40eb60e2a127a10240fe70fdb0cd20ef3173810440d5b136a11a40c181368119f0fe00feb12ca0d720b2e,0xcad0f380f5f0b9a0e830ba6110f0c690e0009f30c98110a0c2f0bab0a530e7c0f170ecc0cba0a180f1214b90cc00b920e54103f0bdd0da70dc609a20bb10d920c0c08dc,0xf6f0dda13970a690a670cb9105109240c440ac40b8d0f8a0c1211550d550f8d0edf0f9d0d470ac70c1512920eca0c460ff00d5a0c60108310fb10530e7f0eeb0ae1094f,0xd630f81114b0e5d0cd80db90fe50b2410a60ddd0a2a140d0bf20e3f0c640e8c0dba0b800d2909e70e3c16d30f1b0b6a10e80e790a7f10f90e520ef50fac10970c480af5,0x112d0f2811710b3911490c0a157c0c4e10ba0ccc0c790fc50c8a0e270a800fc00d150fcc0eef0c3d104a15920bf40c970f5e0fd00d7e10140d960f2e0cc510fe0f420b22,0xfda107712760ce00e670e5711e60d650cff0a950aac11d20d9410860c5e0f140e130d6a0bd60a1a0de514a90bf90a5f0ea10f7c0dbd0f170ed20d530f60101d0c700a9f]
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
    M8R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M8Norm.T0

namespace RectangularH3.BandCoordinate1522.M8Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M8Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xb8d0d821286090b0bba0b7b11400a5c0ea70a330b0d0fb60cb00c250aa00f510d100df60b430ada0bf512530dbd07ab0de010a1084f0e860f450e000ffa0f2e0b830bcc,0x12a0109215680d2a10e6104414f70b6b0fbb0bea0d5311760e6d100e0c3511b60f3d118b0f340bdf104c17cb0db80c5e111714150f09130212fd11120fd612610ed40b81,0x1063120215fc0f2e10070eee142c0e2b11fa0c5b0dfd1432109611f60e2211fb12f611530f870b410fc5183c114b0b39141712ab0d911260124d0ffe107b116d0f5f0d37,0x10fe0e8e14f80c0910c10eed13290c7b11b90cd50f60143e0d980f4c0f7711bf10cf0fee0fa20c1610f31bbb10a70cd2128510d90b4d11f114d710ba11a4126c0cbf0a5e,0xdd60e9110cb0bc60d7b0b9f129c0bc210890c330bbe0fe80e290e250adf10090d790ecd0d9c0b0a0f2f13f60ebe0cc310440def0b9c0f980ead0f490dd6101c0e890c39,0xd950d3d11d00a0b0d0d0d0210f40ae011290c0a0cc1136e0cab0f040e530f700d5c0d360eb40a3f0d72156c0cb308a10fe40f2809bc0f8f0fdb0d0e100910fe0b2909ad]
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
    M8R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M8Norm.T6

namespace RectangularH3.BandCoordinate1522.M8Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M8Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0xe400000000000001b50000000000000000009700000000000000000000000000000000000000000000032b000000000000000000000000000000000000000000000000,0xd1f0cb30e6a0a4a0cc30ae6108409940cab0bdd0af21016097f0caf0c4e0cfb0d960edb0d6a0a440c78153c0d150c040efc0e0b0c6d0ed90fe60f9b0d9b0c8c0ac4080d,0xe1c10050fca0c610cc70c7a107b093c0ea70c0e0b7c0f970d470ef709f70f350cbc0e540ba10aa50c4d14bc0c080a9b0f050e940c2d12830e5c10e90c010ed20dc70a31,0x10840ec110ad093a0d930c5910cd0a7a0ce60a220b210f830bd10d520adf0f170ab40cd50dc90a650d19128a08d60b9a0d010cf20beb101a0d520d3d0be010a70b2f0771,0xf590ebc11d70b470eac0b8812540c4e0fd709ce0b620fff0c8e0e530aeb0d8b0bc50e640e170b1b0fcc17820d740ae611b511dc0d840d480d980cd20e490fa80dfe0b0a,0xfb10db312a70c860e7c0a7f12ec0ae90fc90bfc0b3c0fc90cbf0e660a920e720ed30e630d6509c00dff15390d370a89103a0ef60b820dc20f3113010d480de30e110b54]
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
    M8R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M8Norm.T12

namespace RectangularH3.BandCoordinate1522.M8Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M8Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0xda40cc810b60bf60e230b3511de0bc810bc0d080c25131b0c740df80d580fda0ded0cb10eef09f30ea916140e3f0ca611030de70a2b0ddb1075109e0e9b0f180ba30924,0xccc0dbb10cd0aa40b670b0d0ee80aa40f4a0c290996108b0dd00e250b0a0e4f0bd60c180bf408b00b4614300d2d092d0ee50cef09660e660d740e6a0e990e4a0b710b20,0xde80d510d2208df0cc30ba911d30b2c09fc07b8081b0c730c6e0bc1098a0b4e0b210d5b0c4606510d10122806d50a430b4d0dea0d350e250a020998086c0c820b9407f1,0x328031a021c026c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x127003e0148013300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M8R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M8Norm.T18

namespace RectangularH3.BandCoordinate1522.M8Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 8 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M8R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M8R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M8R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M8R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M8R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M8R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M8R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M8R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M8Norm


namespace RectangularH3.BandCoordinate1522.M8Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 3)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 3) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 3) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 3) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 3) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M8Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M8Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark8_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 8) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 8 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark8_arm_containment1552
end RectangularH3.BandCoordinate1522
