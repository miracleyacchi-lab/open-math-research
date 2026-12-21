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
namespace M16R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0xc36dae0349221f2dffca02f720ba87efe621c97e14cc728f0adbb2b7dc45848edbfb05448907a3971aed4,0x1b53073866b0c555d9604f24659cea7ac5518087fbc62bf65b856df76aaf49ebb67c2e4c0730418af563a,0xf0b11b9b3f20ebcb2a5635837b52cece55e0b76db973de0e43d4e3be5ac0131bbccc5f47bd6e9540c2981,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe86d4ccde7,0x8fc5e5ff2c0000000,0xde3cab9400000000000000000]
private def quoData : Array Nat := #[0x5af036803a5030705c700c005ca050c046e037f042c04ee065405b705930575057603cb073b0561061607d0064b05ee0629052e05ac03d400d3063a07b9047e06a005c7,0x21403c104f30438042c050b04ac03eb055b05a0034c05dd0274073402e304d90287032004dc0698028400c3033a04f104fe050b03b50341042c03b2064103d4032c0601,0x333043001d802ab038f02ea053f03e604b4024805cb05ab0327038a020d02bf04dd0373018d04fc028f06180413048f021201a80590047303ee045d0199021a0276044c,0x1,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 16 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 16 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 16 (row i)) nn res quo word words_read
    (fun i => raw_fit 16 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M16R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M16R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0x4314b6a7ca0000000000000000000000000,0xde317b940100000000000000000000000000000000000,0x6a65ff2c50000000000000000000000000000000000000000000000,0x4314b6a74d0000000000000000000000000000000000000000000000000000000,0x52c8f97fca00000000000000000000000000000000000000000000000000000000000000000,0x52c8f97c01000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 16 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 16 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 16 (row i)) nn res quo word words_read
    (fun i => raw_fit 16 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M16R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M16R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x27ede8e991b91cfe2536b7ae09d4aea1edaab4c84b33728962ea37af9edb5511d314485f5304b930e3950,0xac2fc56cc84ca1e6300608cf1312f61ea2ae8e223326df9b0f0827713f74aa808c834b77c56c07a737403,0x374b9831009e0bd1962bdf4140ea3e9f8772e45fc92f53bb8616f7971fcf6e2431424d1c71ec2ea131b2f,0xeb9a95463da5b7bd2cdecb0d0e5d9c0812bb663501cfbd7b90f82111c589ddddab6e0c7868766172177be,0x9f4000000036c0000000000000030b00000000000000000000000000000000000002690000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b493c2b30e693d9554bec56c54974a0cb1b2ca366bd94]
private def quoData : Array Nat := #[0x5c0197014a00b7011d010502480126015700ac025a0227016801ce00dc00ed025900c10053029f00aa02bc024901b800850186022d0162002e017e010001430207022b,0x100000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000,0x15b00b900f201d1027000ef0013007801550265008e017e01bf01f801fd0278019f01cf011a00b00060024a01d90132009f01a1029f0252026d02090170001500bc0166,0x2a0019000c000800570001003f0016000c0030002c00160016004500190032005200240052003900110031003000030016001d005100040010002f004c0005003a0047,0x0,0x10000000000000000000000000000000000000000000100000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 16 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 16 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 16 (row i)) nn res quo word words_read
    (fun i => raw_fit 16 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M16R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M16R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x27d00000000db0000000000000000000000000000000000000000000000000000269000000001100000,0xf3d1519d45cc4d13d820f46560b798a037e1bfc07dd175212fe2aca4a5176a88646433a074451e5419452,0xd14fe9f4d6c19996b9f80706a95b6abc6937678dfb486d2c6097670e8e9d4ac369119e12f3957b841827d,0xd79e4ccba0c16da96235c6561c537c4d7c06890e48c1397104aeb3dae053ea755b54ab575ea9cf378311e,0x9f4000000036c00000000029c0000000000000000000000000001da000000000000000000000000000000,0xcca4bd112622aa2ec52751314657bb9ea381164daeda503306077509ab3d74c0a4683a605fddbfd4efa5d]
private def quoData : Array Nat := #[0x0,0x25b02c7028501fe02a0034702d1025c0461027204e80521020e032b02b203ab02a60366020503fd031102b802f104a4038f010004b9039a03b8049502a9013500f80301,0x8301c8010e01e600d9015501d40246018701c9000101590126026f003600cf00de003001c90235008a003d0087015800f60248008c009b00b3003b020e014b011e01e4,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x3e601100236029b04c901b40438025702fe0370012b029f010603690179021800e20300035101fc00ed01b0019c011a02e70227003b0262049f015f021e044902b203fa]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 16 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 16 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 16 (row i)) nn res quo word words_read
    (fun i => raw_fit 16 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M16R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M16Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0xc340002da0000e0000034900002200001f20000dfc0003ca000002c00037200000b80002870000efc00026200001c800017e000014c0000c7000028c00030a0000db800032b00007dc00004500008480000ed0000bf8000305000044800009000007a000039700001ac0002d4,0x1b400013000007380000660000b0c00005500005d800016000004f0000246000059c0000ea00007ac00005500001800000870000fbc0000620000bf400025b00008540002df00007680002af000049c0002bb000067c00002e00004c0000073000004000018a0000f5400023a,0xf080003110000b9800033f000020c0002bc0000b2800025600003580000370000b500002ce0000ce400015e00000b400036d0000b9400033d0000e0c0002430000d4c00023b0000e580002c000001300001bb0000ccc00005f00004780003d60000e940001400000c28000181,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e840002d40000ccc0001e7,0x8f0000c5c00025f0000f2c0000000000000000000,0xde00003ca0000b94000000000000000000000000000000000000000000000,0x43000014b00006a40003ca00000000000000000000000000000000000000000000000000000000000000000,0xde00003170000b940000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6a400025f0000f2c000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x43000014b00006a400034d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x52c00008f000097c0003ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x52c00008f000097c000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x27c0002de00008e80001910000b900001cf0000e240001360000b780002e000009d40000ae0000a1c0002da0000ab40000c800004b000033700002880001620000ea000037a0000f9c0002db000055000011d000031400004800005f400013000004b80001300000e38000150,0xac00002fc000056c0000c800004c800021e0000630000006000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0003740000aa80000080000c8000034b000077c0000560000c040003a70000374000003,0x3740000b9000083000010000009e00000bd000019400022b0000df400001400000e800023e00009f800007700002e400005f0000c900002f500003b8000386000016c000379000071c0003cf00006e0000243000014000024d00001c400031e0000c2c0002a1000031800032f,0xeb80001a9000054400023d0000a5800037b0000d2c0000de0000cb00000d00000e5c00019c000008000012b0000b64000235000001c0000fb0000d780003900000f8000021100001c40001890000ddc0001da0000b6c00020c0000784000287000066000017200001740003be,0x9f40000000000000000000000036c00000000000000000000000000000000000000000030b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026900000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800013c00002b000030e00006900003d900005540000be0000c540002c5000049400034a00000c800031b00002c800023600006bc000194,0x27d000000000000000000000000db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000269000000000000000000000000110000000000000,0xf3c000115000019c0001450000cc40000d100003d80000200000f4400025600000b40003980000a0000037e00001bc0003c000007dc000117000052000012f0000e280002ca00004a400011700006a800008600004640000330000a04000344000051c0002540000194000052,0xd140000fe00009f40000d60000c1800019900006b80001f8000007000006a000095800036a0000bc4000293000076400038d0000fb40000860000d2c00006000009740002700000e8c00029d00004ac000036000091000019e000012c0003390000578000384000018000027d,0xd780001e40000cc80003a00000c140002da00009600002350000c640001610000c5000037c00004d40003c0000068800010e000048c00001300009700001040000ae800033d0000ae00000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0x9f40000000000000000000000036c0000000000000000000000000000029c0000000000000000000000000000000000000000000000000000000000000000000000000001da000000000000000000000000000000000000000000000000000000000000000000000000000000,0xcc800024b0000d1000012600002280002a20000ec4000127000051000031400006540003bb00009e8000238000011400024d0000aec0001a50000030000306000007400035000009a800033d000074c00000a000046800003a00006040001fd0000dbc0003d40000ef800025d]
def rd : Array Nat := #[0x3ea835c008dd930cc0082a9a4d80048c0000000000000000000000000000000000000000000000000001,0x8b5d1ec003dc6307c00c58f867400a780000000000000000000000000000000000000000000000000400,0xe2fb5a2c00becabf7000260ca308001d80000000000000000000000000000000000000000000000100000,0x32e898940028e1d5e4006ee7738400efc0000000000000000000000000000000000000000000040000000,0x518cfd68007960dd3000988dbbbc005080000000000000000000000000000000000000000010000000000,0x613d7de8006c429328007b1748b0000f80000000000000000000000000000000000000004000000000000,0x8dd71c8c00ee097e5800f8e1b2a0002bc0000000000000000000000000000000000001000000000000000,0xf745e7d000b3bc7808003f201ed0009f80000000000000000000000000000000000400000000000000000,0xc6a01680008265df4000fae020400c380000000000000000000000000000000100000000000000000000,0xc2f08890004d4e57d0009df3c4b8000f40000000000000000000000000000040000000000000000000000,0xd434a36800ce553834006ac1f6bc00f640000000000000000000000000010000000000000000000000000,0xd0ed3bb800d395518800f13ce6f000a600000000000000000000000004000000000000000000000000000,0xb900000000a7c000000000156000000000000000000000000000001000000000000000000000000000000,0x5131c0800c736f1c4009f870e28001240000000000000000000400000000000000000000000000000000,0x93b786980090406d0800d14b7e64003100000000000000000100000000000000000000000000000000000,0xcabed8ac0088d2f0a800bf9258d40023c0000000000000040000000000000000000000000000000000000,0x370e2bf000edbdc460008361387c002240000000000010000000000000000000000000000000000000000,0x2344cc1c001d4d14d800340616d80056c0000000004000000000000000000000000000000000000000000,0xc1830d480006b639bc001c40395c0028c0000001000000000000000000000000000000000000000000000,0xb13bb2340048c6d1e80088a7127c00c580000400000000000000000000000000000000000000000000000,0x4e75a710004eb5c7e000bdf34cc400a580100000000000000000000000000000000000000000000000000,0x9379f198010000000000000000000000000000000000000000000000000000000,0x17e9d7700100000000000000000000000000000000000000000000000000000000000000000,0x52c8f97c01000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0xba3dc1099ddb47a919e0d0a943466e1abc638b20ee17c388a65b3aa92bb9,0x76f1133e7ba1232cf5b69a5cb7f597eb3c48ec8ce11430c734dd28f0ea5c,0xf645ae121badadda54d49cf196ee881b492ea6b79e27b336639afcd072ee,0xb75212a5204abdf3f6ce0a830729daaa1a75a12ff9f9f51364f6a1eef91d,0x5fc16f226bb4490538a6ed607a93c4dc273bcf6b4c9e12a68a07e9696473,0x1d3e6b307ebf21b4c10bec935df9aac85503b868db24307f392880879aa4,0xe2586da68ea34f87f8f6aec493bb16223c9ae5410c03d8a3c652355c68df,0x4fc67910c4e52b7a2ded91fdc5e48a9a7132cb9adcdf498158d93e45b046,0xd49a21ccf782010218b37368932807d6ad7f72db31231553f4bdf495a08,0x38d7d6390223f4f424a5e8e4fc458d1258c665c897c9eb3ef1bf5a27128d,0x2d77e2b4f7ebfc9e46e38a7d8d5ed24c403dfb89449e24aedee0f305d3d8,0x74e03f93d7c7da9678a0aea4d280d49dd01a2bbaa344d9a08bed5297c741,0xd70000000000000000000000000000000000000000000000000000000,0x58dd796c6036b4dd2c5b462ed22ba89c678c4a6a5cd3d19965a8b0d94d5b,0xa3a61989098cecee1f3258660df07c4baf3ab532e0e1497875d6cc431839,0xe8a1541a79be9b9a2c74c5589dde2a745250405700122b6ea5c9f311334e,0x3b93df3d51cf71dd10c4187aa3e037369d2fa49ad5c5e519448222d4ad31,0x5e6c17bfe353ae17bd53a8a12a855fda5d585fcff446ee9b238c18f60d49,0x843354f898972e32b3c1e4006867217f6f069d40dcd7bbd2985cedabeafc,0x854eb10974e55b063fece5db04c20c7b9362f08d8553ce2c13c4052ecec4,0x9f65b4a8e2e42299c00b2fb6f89a87e4619750580a297a09281190246f2d,0xa180000000000000000000000,0x3220000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M16Norm

namespace RectangularH3.BandCoordinate1522.M16Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M16Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0x1638113312ae0eee10400e87144c11040f1d0f4d0ca513b5141d11df0b5b10c113870f4d1090128c13c11926114410ed0f810bdb0eb50b050a35129b109412a60e23100f,0x143a121c12c50dca0df70d46109e0fd60df60bb50bd4145810db0fc809d90fde11a70ce10f880efe1084166f0f930d840f410a270c440cd80a451204127d11f10bbe0d25,0x16c3152e155211f70fb2116a13b30fdd123f0dd710251a67154d14aa0d381248138b0f6310f412fb14541ac614b012c212ee0d9a104d0df40c1c1510168416900fdc1058,0xc3d0f9c106e092609c109c40ce70b2509ec0a8308b30f820e490ddc080e0b00111d0a6e0d920adf0ca112300ee50e810bbf098509ba086f09160c720f570df10e56099d,0x14660ff312050dba11ef0f1d123a0cba10950b97101914660fb912420ef50f070f950cbb11630fff12f8161f10dc11db10200c320f4309f60c271210110a11a00d970d5c,0x12d20e0e0e120b270e090bd90dae09830c870c7a09dc0f160a980db40a430b110bb80a4b0f1a0df00f1f13880a860c890e6a08ff0c670b830b3b0cd40e160f22083e0a6d]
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
    M16R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M16Norm.T0

namespace RectangularH3.BandCoordinate1522.M16Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M16Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0x148410e012270e7c10fe0f5514230f5d0f670dcc103a153910f1116d0aa6100210b00aa30f580f5012c116cc11ed0f1c10f70dc60fd808c20ca312fe12951219107d0dd3,0x11b710d111650dcd0e710cc90e530ea210b607f10b451369117110f30ba10f53131a0d9610910f56104b15810f830f2811070ebf0d4b0b14094912ac11b810bc0cd10cc4,0xb660bc90ce308540b3108b60bbf0b180a9d08b9076c0d950d420c920a2009060d320b760c370bb70bc20fa40b6a0cf1097307d3090b089e074c0b250bfe0c3609350973,0xf1c10110e8a0bfb0c050cc70e3e0c7d0c8c09f00ad310c20dbf0d610c190ba20d590ae20f4a0edc0e7212ef0c8f0c8610ee0cb30e320cdf09d10d0410dc0fda0ac60cce,0x15e4167214cf10ab10120eab110f0ef712310f450d00181615f214e00ea511ac12180ef3105f13df14761c12124111e012ff0e330f8e10f10c5814cc153f153d0e5d0f8c,0x158f10f114290f9110c60e4110530fdc10f30d8c0da217ff142514260db4109913010a3810f30f2f1357184b11c00cb613d70f0d0fe20bdb095110d510da15430cd80fe9]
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
    M16R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M16Norm.T6

namespace RectangularH3.BandCoordinate1522.M16Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M16Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x87000000000000002e0000000000000000008e000000000000000000000000000000000000000000000065000000000000000000000000000000000000000000000000,0xee511e711390d8a0da10bf70f1c0e9e0f120b370cb1116a10c20dd60a110b9310170c0a0c340e6d0fab15d7107e0de10dde0ce80a940ab007f80e8b0f250ef60f0d0c77,0x103b104710120b670cc80b870d3f0c490df009d80a4a138d0d680fe20a240d09109d0b5c0e350dec0bbb14f10cc10da8116d0c3f0bc40bf007900ec30ef3114b0b5f0a5c,0x17b114e5144010230eba108113550ef20ef90dc90d2c16b5137612280c0b12fb10400cd20fd512d1133b19b71221112114410d3211c90e3e0c7712f915cb16330e8e0f77,0x10100eea0ebf0ce30d870aa80b770cdb0f2809360ad4143a0ea70d9d06c70c9011630b100d830cf60d7513dd0d610af50ee00cdb0b320b0707b30fef0ebd10370a740ac2,0x12df0ff711640ba30e610cc10e680c990c6a0a6a0c4b12e90faf10710dd00e3111b70be711350dc80e7a14600e610dac11690d120f110c7c09b8105e10cb11660ac60cd4]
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
    M16R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M16Norm.T12

namespace RectangularH3.BandCoordinate1522.M16Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M16Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0x1336111012110cbb0df00e0312f40d440cac0e8c0c6210f20ed5111e0a9b0d610ec70c9910330f1b11fc14ca0e8b0e2b0fe00c320f960a430b6e0fae0f9c0f660d620c7c,0x10750f5d11d80b8f0e910b9b0fcb0c460ef20cc20a3a115b0fef10cc09ab0db6102e0a1e0e280f7f116415530e130dbc11f80db80dcf0a52090a0f010cc510f80caa0e49,0x11f70f680fc00b5b0d8b0af90e600c0c0d150cec08c4114a0eef0d16076b0c330cd10ac6097e0f470e1f15980da60fa90edc0ad20c4a0b6908f10de10dfa10d10a5a0b64,0xab00d30110021d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x107007101e2030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M16R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M16Norm.T18

namespace RectangularH3.BandCoordinate1522.M16Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 16 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M16R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M16R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M16R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M16R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M16R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M16R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M16R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M16R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M16Norm


namespace RectangularH3.BandCoordinate1522.M16Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 11)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 11) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 11) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 11) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 11) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M16Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M16Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark16_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 16) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 16 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark16_arm_containment1552
end RectangularH3.BandCoordinate1522
