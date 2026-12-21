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
namespace M5R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0x56487bec58f603570d2e491b9e4816bc59373ab1d8d3780a3be31756a144b6f860c0a360f9782416127ce,0x50cf466d4a9036b95d2d6cd5fde1688553900591987cba553e3fd2884af2e9ee90e76dca8335b344a954c,0x86f0b6cd45240e96efc4279ca7c115f4267f7617130997b3025f2e415d808437a8e83287d765c9f228262,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe875304c1b,0x10efa0547fc0000000,0x627ae28c00000000000000000]
private def quoData : Array Nat := #[0x343033f03f6012404ef0107035204ca03f5042e027e059f042a043e0411041e04ee035d060604e405b204e2056a054303d0037305720386009e0597068a02ef04a80599,0x48f031f066406b907d905f00564026c06f6081a0411071d041607ef05a407b1031205bf059805fb025202e0059104e1052306f5056205b1084e063906ee04d1051607d5,0x510033c011b027904f00213051404e20446030b03d30476021a04250189026f037804290320036702680533024e038503c0008d03570468057b02e1017e0362016803d1,0x10001,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 5 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 5 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 5 (row i)) nn res quo word words_read
    (fun i => raw_fit 5 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M5R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M5R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0xe92ea327ae0000000000000000000000000,0x627e828c0100000000000000000000000000000000000,0x324547fee4000000000000000000000000000000000000000000000,0xe92ea326bd0000000000000000000000000000000000000000000000000000000,0xba90e153ae00000000000000000000000000000000000000000000000000000000000000000,0xba90e15001000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 5 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 5 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 5 (row i)) nn res quo word words_read
    (fun i => raw_fit 5 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M5R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M5R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x5cb14bf10cbd01cfa0d727af4144a435d019c3852d6c8e0f45f5335d99bdb0d77b414aa6cbe86ba5a0c5f,0xac2fc56cc84ca1e6337408cf1312f61ea2ae8e223326df9b0f0827713ce5aa905c834b77c56c07a737403,0x83548f976a8357177d216da73045de1e038b647c9ea4b59fdb739e14e221dbab758e8ac9d55ee9d6375a1,0x3c79e189e470b30cdd5a4b932e0018a72367193d0523d9376c8404674d02390397dd58135076f7918abc2,0xf280000000160000000000000002e500000000000000000000000000000000000003820000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b4a272b30e693d9554bec56c54974a52f1b2ca3644594]
private def quoData : Array Nat := #[0x1f8013e022402980166005e016a015f022800d6015b013a031f011301d401890101004e01fe0041023a031701fe02f5023b021d011301be0017021e02dc01e903050063,0x10000000000000000000000000000000000000000,0x2501bf02cd0024027500c8000d020301ff02e8006003160110012600e8014b026d010802a20196029500d002500277003600cd02e501ac003b02af033d005c01da025e,0x17f00e2006e004c030e0010023900c6007201ae019000c800c4026a00df01c302dc014302e3020400a001ba01ad001e00cc010702d90028009301a902a5002f02060282,0x0,0x10000000000000000000000000000000000000000000100000000000000010000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 5 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 5 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 5 (row i)) nn res quo word words_read
    (fun i => raw_fit 5 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M5R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M5R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x3ca00000000580000000000000000000000000000000000000000000000000000382000000036400000,0x4c776599983d39cd1b8f651f706c081f592169ed9f0959f0bf864f7a20a4a92e50f3731cc51c4296846fe,0xb3f20db50eb16f70c23fcd4135573d24bba82772c31ca1eee292c8b0a9f97ff6daa5cae48dd3f91745e3e,0xd79e4ccba0c16da96235c65610037c43fc06890e48c1397104aeb3d0a453ea755b54ab575ea9cf378311e,0xf28000000016000000000037900000000000000000000000000033c000000000000000000000000000000,0x686a8f8cecccf1f6aad773f91a01b078ca1ad443a832ff68896050bbd6a2e6f791f5d7a3e4f10208400a7]
private def quoData : Array Nat := #[0x0,0x24001270107006a00d5004a020402ca01dd0093012e02b402a401eb02e901fd011801ff01f102b803320315026e0300034b0217013801fc0013023e01e702960180025d,0x1000000000001000100000001000000000001000100000000000100000001000100000000000100010001000100000000000000000001000100010001,0x100000001000000000000000000000000000000000000000100000000000000000000000000000000000000000000,0x0,0x2000000000001000200000002000100020001000000010000000200000001000000010001000100010001000000000001000000000001000200000001000200010002]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 5 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 5 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 5 (row i)) nn res quo word words_read
    (fun i => raw_fit 5 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M5R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M5Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0x5640000870000bec0000580000f60000035000070c00012e00004900001b90000e480000160000bc400019300007380002b10000d8c000137000080800023b0000e3000017500006a00001440000b6c00038600000c00000a3000060c000397000082400001600001240003ce,0x50c0000f4000066c00014a000090000036b000095c00012d00006cc00015f0000de00001680000854000139000000400019100009840003cb0000a5400013e00003fc00012800008480002f20000e9c0002e900000e400036d0000ca800003300005b00003440000a9400014c,0x86c00030b00006cc00014500002400000e900006ec0003c400002780001ca00007c00001150000f400002670000f74000217000013000009900007b000030200005f00002e4000015c000180000084000037a00008e8000032000087c00017600005c80001f20000280000262,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e84000353000004c00001b,0x10e0000fa000005400007fc0000000000000000000,0x6240003ae000028c000000000000000000000000000000000000000000000,0xe900002ea00003240003ae00000000000000000000000000000000000000000000000000000000000000000,0x6240003e8000028c0000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x32400005400007fc0002e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xe900002ea00003240002bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xba800010e00001500003ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xba800010e0000150000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5c80003140000bf000010c0000bd000001c0000fa00000d700002780002f400001440000a4000035c00010100009c000038500002d40002c80000e0c0003450000f500003350000d980001bd0000b0c0001770000b4000014a0000a6c0000be00008680003a50000a0c00005f,0xac00002fc000056c0000c800004c800021e0000630000374000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0000e50000aa80001050000c8000034b000077c0000560000c040003a70000374000003,0x8340001480000f9400036a0000834000171000077c00012100006d800027300000440001de00001e00000380000b6400007c00009e800024b000059c0003db00007380001e100004e00002210000db80002b7000058c00028a0000c9c0001550000ee80001d600003740001a1,0x3c400039e00001880001e400007080003300000cdc00015a00004b80001320000e000000180000a70000236000071800013d000005000023d000093400036c0000840000046000074c000102000039000003900007dc000158000013400010700006f400039100008a80003c2,0xf28000000000000000000000001600000000000000000000000000000000000000000002e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038200000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800022700002b000030e00006900003d900005540000be0000c540002c5000049400034a000052c00031b00002c80002360000444000194,0x3ca0000000000000000000000005800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000382000000000000000000000003640000000000000,0x4c4000376000059800019800003d000039c0000d1800038f00006500001f7000006c00000800001f400019200001680001ed00009f000009500009f00000bf00008640000f70000a200000a40000a900002e500000f000037300001cc0000510000c4000029600008440002fe,0xb3c0003200000db400010e0000b140002f700000c000023f0000cd4000013000055400033d00002480003ba00008240003720000c300001ca00001ec0002e2000092c00008b00000a80001f900007fc00036d0000aa40001ca0000e480000dd00003f8000117000045c00023e,0xd780001e40000cc80003a00000c140002da00009600002350000c64000161000000000037c000043c0003c0000068800010e000048c00001300009700001040000ae800033d00000a40000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0xf28000000000000000000000001600000000000000000000000000000037900000000000000000000000000000000000000000000000000000000000000000000000000033c000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6840002a80000f8c0000ec0000ccc00031f00006a80002d7000073c0003910000a000001b0000078c0000a10000ad40000430000a8000032f0000f68000089000060400010b0000bd40002a20000e6c00037900001f40001d70000a3c00024f000010000020800004000000a7]
def rd : Array Nat := #[0xe6be80840067a17ee8001a1bdaa4001d00000000000000000000000000000000000000000000000000001,0x76bcd29400a44259bc006190c10c004e00000000000000000000000000000000000000000000000000400,0x2dc3383400e1bb40a000fa363ab8006780000000000000000000000000000000000000000000000100000,0xa36ca560002fc06108005409309400dac0000000000000000000000000000000000000000000040000000,0xf30ffb1c006c10f25000ef016d9400ae00000000000000000000000000000000000000000010000000000,0x4f64e390007742c55400c8025f80002840000000000000000000000000000000000000004000000000000,0xb48b5854003d6c907c00c1d58aac00a880000000000000000000000000000000000001000000000000000,0x77a6f0ec00a29ab80400033893b400a400000000000000000000000000000000000400000000000000000,0x6c8dfbac000cb6647c00672506c4008080000000000000000000000000000000100000000000000000000,0xf7b3662400f4c14bec00685131fc006e80000000000000000000000000000040000000000000000000000,0xf4542384001fd5f0f40004c45740000200000000000000000000000000010000000000000000000000000,0x9f76b7080045f2c7bc001a093b1000cb40000000000000000000000004000000000000000000000000000,0xdc40000000d68000000000350000000000000000000000000000001000000000000000000000000000000,0x3fa74f80004d18f57000bfa225fc00cc80000000000000000000400000000000000000000000000000000,0x32d4f81000399a24f0002ccfb430005c80000000000000000100000000000000000000000000000000000,0x9749c628000d9ea49400817269d800cf80000000000000040000000000000000000000000000000000000,0x87fdc5380008f706c000340b8ecc0035c0000000000010000000000000000000000000000000000000000,0x91116df400224b7558008675ad60003780000000004000000000000000000000000000000000000000000,0x33ae22e400df6a6f9c000f25e87800f0c0000001000000000000000000000000000000000000000000000,0x2f3dc7f000284c3f4800aafec214001ec0000400000000000000000000000000000000000000000000000,0x7d56d694008bc0c96400d5b864e8004700100000000000000000000000000000000000000000000000000,0xbd4f0e94010000000000000000000000000000000000000000000000000000000,0x44dfc4ec0100000000000000000000000000000000000000000000000000000000000000000,0xba90e15001000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x388f4544da83d226ce3823a21790417576359cf7bb513afba90175f06b0,0x8d93e975ffd91bbdff2634bd804d46edf088e69c04744cafcc4365ff3ade,0x7654ca2b306306e1973f6b87c126a98aa82bc5464657edd12b8e4fa890ae,0xf32f106a4e4d20d864785245ba237baac6ea2cc5da1a4ca98583244cc409,0x45c5fb3e2acf8f0c2e7b44dc20eb7b6c47aace763c3d129962e571463438,0xe9a3db1641e61ef2a419e596e1933d2598973ec549a86267639959d7d36b,0x2fa30bd01b33ae6981a1144c5de62945a2465d943cf53c4ac7a71be1e9e8,0x5690f0c82123395060012646df2d4cd6e51ec54d5b20e0e60d7e5ab9a353,0xa74565158b93bc47df06df9a99aafa8193af0282e9f574b51822068912cb,0x954fee6e91a2e0ed806f3cc5ed235cd5a230c4bb750268a8615e3d28a05f,0xa0b3cd57035cbbb5e45c2344681a76d610046fc463e83e67a79526b53850,0xc51b17792f6dab45d7bcdf6995279849cc95bd93c1e8268a060f5ada8e99,0x1060000000000000000000000000000000000000000000000000000000,0xed01aac7632339b2edcfe0a9ac1f9b3e0b87a7b36be366ff482fda8287e6,0x14e62ba0ba55dd09568426083e9e987524a7052a31b2aaa68f1f5971e2b7,0xb9d19c7dc1a339aae2d48c6a441b0a91b8c399a34ee29a1c519e90a596ef,0x7c752736751f485cb89a44acd156ca59b5245430cab303d33a81a4a8f309,0xc9eaf36d74b88618e16ca05778c541b244154283c4ab398e4b1f9eac54ec,0x71452b2365cacc4d4cd92e929c3d878569a23da48b63ac1e5b1ad3e674c4,0x4c6ca545a6551dc10cf7f9e3f4535766e82765470c28a8879db0a31d6e7e,0x5536436a04b76f7a536a2c1205a0cf963c613e5dbdec2bc1844201421516,0x17c0000000000000000000000,0x1000000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M5Norm

namespace RectangularH3.BandCoordinate1522.M5Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M5Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0x9170fa20dcb0a350c230bdd0c4b0c240a0c0a480989083a0ae009c60a380b110c3c0bdc0c0c0c180ea60d0f0aac0b36106f0f5406150f860def07f30f4910f007d30b07,0x115d141f16710e08127b10440f74122f0f3a0ef30c950c900d670e830d860f6210b30dd60f2c101b1269123e0cc80e7d17a818dd0989122712f40ea510b512580a570e1e,0xc1b0ebc10da08ce0daf0c660b220d810d310b9d08340bf809160dc90a450bb30a770a610be80a5b0d3b0c16099708f0100b110d08f309a90baa09070ab90e20080e083c,0xf6514260fb608d80d330d2c0c7b0eae0c080f240b030c7b0b4a0af60d1d0d3f0cd9115510480d7b0d1b105e0c360bc41308129f0a240f2c0ee507c70b8812ca08f307f0,0xd9014ca13a60d670d3e0d2e0e7810490f600d0c08950e180d000f640de510150d6a0b7d0e730ead12ca13740d090c04140d13290aae0dc40dc70b080f61132409b60aa5,0xf5515eb13b00c971321113c117512180f5b116b0d6d0c7e0ecb0ef4100a10d60fac0eca12c20fb71471119b0f730d4d15ea15050ab70ff311300b6e115e14ee0b570ef6]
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
    M5R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M5Norm.T0

namespace RectangularH3.BandCoordinate1522.M5Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M5Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xccb108f0e3409580bf509010a5b0e3109a10abf06a30b7409bf0b8e0c030bc2097008d70ca10b6c0da912060881086a10920fc509830c8c0b5e09670d39108806140689,0xadc0e610a8605430b1f08a908de0c9e09240b13095d0a0c0977081c0ae80a3109180a430c5f09b00a410ba0080d08610d230b55063c0c450a9f062d0afb0e64050706bf,0xd28152b12740a55100d0e870f3e0e3f0d480e5a0ca20b6d0b340d570d7d0e930de1118b10e10f7611040e940c9a0ce5129e10ce0a1011410d6b0c230d78142c09fe0c36,0x12a1185912b00d1a10ae102d0f9f146a0c900ca80a480dfe0ce50f950faf10360dbe0f29123c10c70f0112990b530a38168f162b0e1610b60f250a5b0e9416470afd0af3,0x114e14d610040a2a0d580cf60b360f670c260cda07b70d370acc0d840e620ed70b680b5a0e050bfb0e8111c5099b0a35128613860b2b0e9d0f6e08290d3d12d9080e07e4,0xe7a13fa14950b6410d30e7610640e000b9a0f770ca309f80c200df50e550dc10d861189117d106311500ff70cf50d5113e812ab0ac80fea0fc60d7b0e4813da0aa70cbb]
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
    M5R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M5Norm.T6

namespace RectangularH3.BandCoordinate1522.M5Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M5Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0xfb0000000000000016000000000000000000e60000000000000000000000000000000000000000000000d7000000000000000000000000000000000000000000000000,0xfa3170d16480bfa137e0f74101310750dfd0f1e0d520dfb0d76104f13a911d30eb710c013161310133f0fff0c8f0da215be14ff0e0c10ea13200dc610bf157d0a320dc5,0xe310f600e8e087b0d0409310b2d0d8a08c00afc073509d708570bf30b4b0c05090a09290ca30c5d0dcc10de078c08ac0fa00f3e0a1d0bdd0b930a740c460eb006ca0806,0xfe01721168c0dc213a30fc0103812d60e330e6c0b4f0cc90d450f770ece0f620fd20e691117102912fb12320df60c0616e4163f0b1a11180dfc0e290fba159d0a370cd7,0x102810fb12ad0bd811ed0c200cee100d0cb80e650b5f0bbc0cb30be80ce80dab0f660fa50e0e0fd111e113ab0bbd0cfe13e2138e09c40d1f11360bbf0e5f0f9d08650b6b,0xf64118e0f4b09e50cca0e880d2b0e350a930da20b4c09ac0aed0b510c730cb00cd80ffc0f5c0d5c0d7c0f210b090c22122511ef08ea0eae0e2609600c761042092e0adc]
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
    M5R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M5Norm.T12

namespace RectangularH3.BandCoordinate1522.M5Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M5Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0xef012c1102f0b270efc0eef0c51113d0b7d096c08530bef08d30d200c1c0dfe0d7a0d840e2d0dfb0e020eed090d0a72132e13c50b4b0f6f0ebc09650d51107c09080a1b,0xe81130211030b19108b0e320f6f0fce0cc50f510c970b760db70d720e3c0e6a0c150d530fe40fef116810eb0d2b0c83135412510a670e6310950963108113ab0a0a0c7f,0xc8b0f210d96074e0b7b0a3908720d1307b909120597070306580a0107ee0a230a9b0a2c090f08e10ae00cf6076c07bf0cec0dd106270ca808d6091c092a0c5f0571074f,0x570046001200420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xbd0044001500ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M5R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M5Norm.T18

namespace RectangularH3.BandCoordinate1522.M5Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 5 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M5R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M5R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M5R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M5R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M5R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M5R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M5R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M5R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M5Norm


namespace RectangularH3.BandCoordinate1522.M5Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 0)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 0) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 0) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 0) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 0) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M5Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M5Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark5_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 5) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 5 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark5_arm_containment1552
end RectangularH3.BandCoordinate1522
