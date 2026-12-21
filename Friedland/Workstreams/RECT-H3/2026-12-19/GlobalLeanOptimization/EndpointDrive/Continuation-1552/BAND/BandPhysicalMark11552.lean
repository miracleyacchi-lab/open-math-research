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
namespace M1R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0xcda7942a78d648c0cd43931b75ad12530c29bb5a43b0ed2e6bab072c23a3951484a975f85f1449c361909,0x3f001efaec82860426be6ae2a5f625e99a574782756e097a0766a3891561413a4cfface03002b19b12120,0x441b9896ba3d2d23c1015f418ecdff02c4abd24f7ec7f773914e68189f62175b25eae5dc2daee7313e901,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe844fd0b0d,0x1fbc99444000000000,0xad37d6cc00000000000000000]
private def quoData : Array Nat := #[0x26202d7040c01b0041500fe022803b003a503af01e8048503b202f60306032603e3022504e3031704ba03e8046904c502bd02d6045f031b007104ba05c70245045003dd,0x29602ff032404b3047a039202df0305041b056f01c504370368061b034e04da02f0032903bb0441015202e50348039b030904ed043c03f104a7037004b10239026f0497,0x13901df00ed0111018f014a027201af01f900fd02a0028c016501bb00e6012e02500172009d0272010702ce01fa01fc00d900ea028001e9017c01df00c0010e01500219,0x100000000,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 1 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 1 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 1 (row i)) nn res quo word words_read
    (fun i => raw_fit 1 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M1R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M1R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0x1b5db3437d0000000000000000000000000,0xad3266cc0100000000000000000000000000000000000,0x34144402e7000000000000000000000000000000000000000000000,0x1b5db3412d0000000000000000000000000000000000000000000000000000000,0x76dfb5137d00000000000000000000000000000000000000000000000000000000000000000,0x76dfb51001000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 1 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 1 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 1 (row i)) nn res quo word words_read
    (fun i => raw_fit 1 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M1R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M1R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x96db4828a058a572b2feb046a97cfa75d1dda4150a85382a4d895297cae8445ddec4bfb7add3e76563cab,0xac2fc56cc84ca1e632cb08cf1312f61ea2ae8e223326df9b0f0827713ee2aaa0bc834b77c56c07a737403,0x27d56b36eea39e64f8da583beb5cc584374c043c87ee48a95daf9cd4bd401828b00b39e6f81bec65af87b,0x15603b350b9f0e10f27d826cb1149b1b8d032ee8f282bccc6c5fd70ef195f20f2ab21c32c8fd5d859ee56,0x8a40000000e80000000000000001f5000000000000000000000000000000000000007b0000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b48662b30e693d9554bec56c54974a8d71b2ca367a594]
private def quoData : Array Nat := #[0x1dc01ef0286029601cd00e0027701cb029001150273023b036a01e9020501d0022700ae01dc01ac0240042102f40373022c02a1021d023d002d029d02f8025003ad0188,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4b01a5029d0058027c00cf000e01da01f102e1006602ef01280142010c0173025c0123027b01800259010002490258004400e902e601c5007f02a30310005501bd0248,0x15b00cd0063004502c4000f020400b300670185016b00b500b2023000ca019802960125029d01d4009101900184001b00b800ee02940024008501810264002b01d50245,0x0,0x10000000000000000000000000000000000000000000000000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 1 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 1 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 1 (row i)) nn res quo word words_read
    (fun i => raw_fit 1 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M1R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M1R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x22900000003a0000000000000000000000000000000000000000000000000000007b000000004b00000,0x6a823bca2f4be6d9a492fa16abdebd14ca2cdaf6ea802270b45413c3a92440083690edd5956f388889a1a,0x72de1411f0c0e9229141a7b117b4fb63e53faee1e74b4f157626a0c3bac410f077703b4b17a4afd47763c,0xd79e4ccba0c16da96235c6561cc37c07fc06890e48c1397104aeb3d89853ea755b54ab575ea9cf378311e,0x8a40000000e800000000002b8000000000000000000000000000148000000000000000000000000000000,0xbc7e33a7b473fbe37cf2cfe2b160a6766652e99cf89dcc48b402536d70b22aeece289185ab10e9c639c66]
private def quoData : Array Nat := #[0x0,0x307022e016d014f0197014202e103740344012e02c3041803470261035902cd020502e3023b038703e20411031f043603b2021202ce031c01830396023c027b019b02f1,0x1000370021003b001a002900390047002f00370000002a0024004c00060019001b000600370045001100070011002a001f00470011001300160007004000280023003b,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x184006e0062008a01ad00550168014000d3010f005800c700340163004b0087007d011b013200a8005900ee0051006901470046001000eb018900340084017f0088012e]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 1 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 1 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 1 (row i)) nn res quo word words_read
    (fun i => raw_fit 1 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M1R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M1Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0xcd800027900004280002780000d6400008c00000cc00014300009300001b700005ac00011200005300000c200009b800035a000043800030e0000d2c00026b0000ab00000720000c200003a3000095000014800004a80001750000f840001f100004480001c30000618000109,0x3f00000010000ef80002ec000082800006000004240002be00006ac00022a00005f40002250000e980001a5000074400038200007540002e000009780002070000668000238000091400016100004100003a40000cfc0003ac0000e0000030000002b000019b0000120000120,0x4400001b900008940002ba00003d00002d200003c000010100005f40000180000ecc0001ff000002c00004a0000bd000024f00007ec00007f000077000039100004e4000281000089c00036200001740001b200005e80002e50000dc00002da0000ee400033100003e8000101,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e8400004f0000d0800030d,0x1fb0000c9800014400004000000000000000000000,0xad000037d00006cc000000000000000000000000000000000000000000000,0x1b40001db000034000037d00000000000000000000000000000000000000000000000000000000000000000,0xad000032600006cc0000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x34000014400004000002e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1b40001db000034000012d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x76c0001fb000051000037d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x76c0001fb0000510000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x96c0001b400008280000a0000058800025700002b00002fe0000b0400006a000097c0000fa000075c00011d0000da400001500000a8000053000082800024d000089400012900007c80002e800004440001dd0000ec40000bf0000b780002dd00003e4000365000063c0000ab,0xac00002fc000056c0000c800004c800021e00006300002cb000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0002e20000aa800020b0000c8000034b000077c0000560000c040003a70000374000003,0x27c0001560000b340002ee0000a380001e600004f80000da00005800003be0000b5c0000c500008400003740000c0400003c000087c0002e400008a800015d0000af80001cd00004bc000140000018000028b00000080003390000e6c0003810000bec0000650000af800007b,0x1540002030000b3400010b00009f00000e100000f000027d00008240002cb000011400009b00001b80000d0000032c0002e80000f2800002b0000ccc00006c00005fc0001700000ef00001950000f200000f20000ab000021c000032c00008f0000d5c00018500009ec000256,0x8a400000000000000000000000e800000000000000000000000000000000000000000001f50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b00000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800006600002b000030e00006900003d900005540000be0000c540002c5000049400034a00008d400031b00002c800023600007a4000194,0x229000000000000000000000003a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b0000000000000000000000004b0000000000000,0x6a80000230000bc800022f00004bc00026d00009a40000920000fa000016a0000bdc0002bd000014c0000a20000cd80002f60000ea800000200002700000b4000054000013c00003a8000124000040000008300006900000ed0000d580001560000f38000088000089800021a,0x72c0001e100004100001f00000c0c00029200002900001410000a7800031100007b40000fb000063c0002530000fac0002e10000e740000b40000f14000176000026800020c00003b80002c4000010c000307000077000003b00004b000017a00004ac0003d4000077400023c,0xd780001e40000cc80003a00000c140002da00009600002350000c640001610000cc000037c000007c0003c0000068800010e000048c00001300009700001040000ae800033d00008980000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0x8a400000000000000000000000e80000000000000000000000000000002b8000000000000000000000000000000000000000000000000000000000000000000000000000148000000000000000000000000000000000000000000000000000000000000000000000000000000,0xbc40003e300003a40003b4000073c0003be000037c0000f20000cfc00022b00001600000a6000076400026500002e800019c0000f880001dc0000c480000b400000240001360000d700000b200002ac0002ec0000e2800009100008580002b100000e80001c6000039c000066]
def rd : Array Nat := #[0x83461f14004183e45c00323a3218003580000000000000000000000000000000000000000000000000001,0xd9966a50001a0d8a640065b87354003680000000000000000000000000000000000000000000000000400,0x674ddc3400e4681e2c0032adc388007f40000000000000000000000000000000000000000000000100000,0xd5537cc80005b44c7c003d08bf38003dc0000000000000000000000000000000000000000000040000000,0x74dd00d4008f211cf400877dfa5800f640000000000000000000000000000000000000000010000000000,0x711fc2a4009d5d35f800086059a400ae40000000000000000000000000000000000000004000000000000,0xcfe0e91800b4d8c90c00cb19f5ec001b00000000000000000000000000000000000001000000000000000,0x5b466ac8005b287680000dce01f0005e80000000000000000000000000000000000400000000000000000,0x86f764c0002a3356d800bc284d240013c0000000000000000000000000000000100000000000000000000,0x8efeb6a400debc352c00bc34a3b8000a40000000000000000000000000000040000000000000000000000,0x8dfa31200009139370003316216c00df00000000000000000000000000010000000000000000000000000,0xdb77088800116c314c0020bbb940006880000000000000000000000004000000000000000000000000000,0xf5c0000000ea80000000000c7000000000000000000000000000001000000000000000000000000000000,0x26a7216800ceecb15400eb7556dc004d40000000000000000000400000000000000000000000000000000,0xe5aa71d000e3d148d8009cdd1394006fc0000000000000000100000000000000000000000000000000000,0xddb054fc009307971c00d73173f0004700000000000000040000000000000000000000000000000000000,0x27ab27cc007e5886240039aaefa800bc00000000000010000000000000000000000000000000000000000,0x6bb2c12800fa9ec87000076d490400da80000000004000000000000000000000000000000000000000000,0xc353c1a000d4e63038003ec07ea8006a80000001000000000000000000000000000000000000000000000,0x28ea540400c42ff6cc00a562f1d8005340000400000000000000000000000000000000000000000000000,0x8b3731dc0034b5d520008cbb97a8009580100000000000000000000000000000000000000000000000000,0x493c7ec8010000000000000000000000000000000000000000000000000000000,0x5a880800100000000000000000000000000000000000000000000000000000000000000000,0x76dfb51001000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0xab91886a8ae300969df7ed4ed25bbbe73d684c9db16c642ed6ac7d031685,0x20db9cc9c0a79cf257d6413434b1cd66f1ddb0c84de4dce6255a113e497b,0x77a9b426b8f06e45249d7ce99d784ab9e3d725e05ec2b202fe3ebb3ad510,0x694aaa1c0f4e6e8a0fcecd5ac9c7b1deb60b656326394bb5382f33c855aa,0xd6662d562fc4912cd1c915b14abfe99fa71c7e1c76f42c946535ad9575bc,0xaea35824f7c83c957153a62875b54b0c53e9380a5a68571717b9843bed6a,0x5d7694ca30d8852d06e5db7397f2ffa9e7bdb9a503c170b4deeee127a1da,0xf839185233c584f5d3323ed052c5972e6809e8643b97fe78d4ee9a15f285,0x393d9ed87e52ade0fd20a72f43a63a7de01b5ca70e69e32b7f8f8f8054da,0x3b7efc66bd57468141dcdccb1ecf355c7122ef02083b8cca58236aaa45a1,0x86e50ee1797e4154937d4b05fb8f0af39b58f6727edbfaf56ba518efae2f,0xe32a7401c512a147014434027ca79ce931f1f5e2c0a899d1a6f2ddc6598d,0x2ae0000000000000000000000000000000000000000000000000000000,0xf2a3659a06191df51b8a1fb1b02f0030721aba0c240edb2a293ba286744e,0x9250865d483acd206c208ad8bbbbae2edd246e7fe5027c371ef1332dc9ec,0xeeaad8b2a384c48cd3b15b6158cb4ea2b23152b677dc428a2d15bdd624a7,0x7bf3d3a1d78a5d6c94ef46b1c6583f71fb7c4547637b61ea74419879d3e3,0xdc3fb9c051ffcd9948ab8ed9ade735d1c595489c12d5a00c4715a91f16f,0xa566f2a46a23ea4b83f3b2b588812e003315ab9e536af11fc178d58b9c6,0xe548236fed291c34f416cd4c35c65a8ceb2e93b71e883609dd75572d75f9,0x6a068d726a16d946979db3372c636813de7ad29fad7910985ade8fa4b424,0xc0c0000000000000000000000,0x1cd0000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M1Norm

namespace RectangularH3.BandCoordinate1522.M1Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M1Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0x101b11e8137f117d11b511ef0b21116914510d8c0f9f0e510a5d0d1112771159151708d413550d0c0cf410e1124f111f0ece109710f90d8f148e109b12c010cf0e6b0bbd,0xbf30b0e11c40e720f740e1b0c020db60e360dc60d500cc0099c0e1d0efa0cb10d5208f00e34099f0b260de10bb70bb00c2010ea0d690ca510f90df90db10bcd0a7207a8,0xe310f9710c60ffa103f11ab09980d450ed20e7e0e0c0d72093f0c591201116e12180a1f11460cb609510f170c5c0d360ab50f3a0e1d105013d60ea011900ecc0b2208d2,0xe6b114712b40ec70ee711180bd910530e8e0b200da80c8708f90cd90f0b0e400deb0800100c0d3d0b7f0fec0f0f0feb0f39111110db0ef2119c0f520ee80fc30afa07bc,0x130412d012f3135a12c613cf0c630feb13000f0811b20f3c0b4a102313e8106512780ad8131e0f3d0cf913200f6311460f11154312c60ec714ce1294105312a10d6808e7,0xc050eaf108b0f870f250fd209250d3c102c0e6a0b4c0d080af90d060dd50e07111709380f7c09180af10f040ea20b350d9010120e160dc011720dd10f120b430bef0936]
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
    M1R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M1Norm.T0

namespace RectangularH3.BandCoordinate1522.M1Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M1Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0x10041242157d11fa138f10260c4611a11384114f0fc60fdf0d6a0fc11370129b13d808ce125c0ddc0dd0128210d80de00fa5117b0f78101713d510ed13580fb20fe00c37,0xebf0f06104410a2110c0f170b190dbd12070e340c300d960af70dd60eed0ee5116d08000fb30a050aa00f470f410ba10e2f12100ecc0a110fe20dc40e0a0ca90c1009d1,0xb7f0c590d880b4a0e9c0d9707960b730c620cb70a730a8a06840b780b7a08900a9904cd0baf06d30a020cdc0b67098b0b2b0b610a0e0a080d480abd0d9709de0a6406b9,0xfb50dc610ab0dc812d00f400a0a10ab0e770dea0cca0ccd08a30d8111f510d20dcf07d212670ca20a8310a00e4b11760f1111b7124a0dd111470d600fb7118e0aab0853,0x11280fdf13b4106f10930e590c18105210ee0cf50d560f9b0bc50fb2113611170f810a4d12370c8f0bb010a90f330dc60fb2134f12240d4a11cb0ed00ea910230b3508f5,0xf4512800e500d930e9110220833100c0e7e0a4409b00c2a0b720c880f180df90f5709d5112a0bb6091f0f810e370da40d5310f20f910b990ed30cd50c660ed00a3807e4]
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
    M1R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M1Norm.T6

namespace RectangularH3.BandCoordinate1522.M1Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M1Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x1770000000000000276000000000000000001d90000000000000000000000000000000000000000000000df000000000000000000000000000000000000000000000000,0xaf80c750d340d490dae0f2809920b780ca90c0a0aed084209490cc10c570a100c7c07130c9408df08240b7b0b29098608420f980c910a320ec00e6509a00b74089505a2,0xd1c0f7010f60fba0ec30f4f07d910f5104a0c2c0cc30e8a0cbb0dce127810e8113e0c3413d90d2c0ba10f36103a0de50f01131f119d0f6013aa0f5810ef0fd50bef0943,0x10ec1161122f118c11b6123c0cd00f4910990ce40f210c240a430f0311ac1048125a097012030e4d0a7a11440e750f310ba6119510f30edc13db11f20f2211d10ba40865,0xe430ef70e790fd912150e3008bf0d450df30ed90c5a0b300a460b5f0e480f9d0fe40b350f850bd80ad70f5f0d320ec30b090e880b520eb812ea0edb0ce50c0f0ab007e3,0xac10f360e000c100c140e6707650d200ba909b30b400b47076c0af10c9a0a7d0cee08b10e970a7c0ab90e1b0c040c360e940e5e0c3c0cb70d4c0b750ddc0c850ad206de]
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
    M1R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M1Norm.T12

namespace RectangularH3.BandCoordinate1522.M1Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M1Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0xcb70cf40e060d340d410dc0078f093a0bc90b140b880aea07380bf80ddd0d7b0dec09f90e6c08f809940d8a09b00be00c700fd50c000bbd0ea50b390ca40bb6095706ae,0xd2110530eb80f220f9c0f9d06c00f5610090e6f0ae50b710c340ccf0fe11249112508fb125d0b0709550d550f640cef0c461144107e0c9310460dfc0c580f460abd0954,0xc5b108312530f330ef310540bb510900fea0da00d070e420bae11e011610e3210f509c412db0b680c4511c80ef00e4c0e6d10fe0ee00d030e750e1810280fbf0db10950,0x53016a009e00e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xd900e70094019800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M1R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M1Norm.T18

namespace RectangularH3.BandCoordinate1522.M1Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 1 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M1R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M1R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M1R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M1R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M1R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M1R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M1R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M1R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M1Norm


namespace RectangularH3.BandCoordinate1522.M1Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inl 1)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inl 1) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inl 1) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inl 1) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inl 1) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M1Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M1Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark1_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 1) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 1 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark1_arm_containment1552
end RectangularH3.BandCoordinate1522
