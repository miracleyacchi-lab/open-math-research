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
namespace M6R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0x7610d8752bd69714f48b90734e0d9f7fe6602af35f00675db505c0e6fc1f022671ac9089ef838e320e66a,0xc357bde8aff0de634359a66cb3269d958ca45103b457051ee303bdada899697e2f93437b3e4995d02f4e1,0x45fa03e357cd020b8436d2f274779ef2e9ba1c971dd0c72614ea4214978037027d5c4100073218db66977,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe864a5f2f3,0x5582673980000000,0xc89a665400000000000000000]
private def quoData : Array Nat := #[0x24002450325018d033a00c0020b030e02fd02c101b603930347028802b302af031001d103fa029503e8038a03a303f9029c028403690292005b03d604aa021e039e031a,0x4190395059e070506b9055005fa037d0673077d0283060f040e075c042e06010293043a05ab05cd01e6021c047a041d0403077403a4047106ee047a069f0516054d0791,0x41e02ab013401b1048d019f04d60453033a02be031f03c101960459013301ec034c037b02cf037f01ac04bb023f02b7036500e7028c039f043301f5017103b401ce03f0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 6 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 6 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 6 (row i)) nn res quo word words_read
    (fun i => raw_fit 6 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M6R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M6R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0xe785b4c1a60000000000000000000000000,0xc89606540100000000000000000000000000000000000,0x4c267399ee000000000000000000000000000000000000000000000,0xe785b4c1360000000000000000000000000000000000000000000000000000000,0x16c0599da600000000000000000000000000000000000000000000000000000000000000000,0x16c0599c01000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 6 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 6 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 6 (row i)) nn res quo word words_read
    (fun i => raw_fit 6 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M6R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M6R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x128235bad3b8f9398b3473589bac673358a25989944e31cfc73f9f9d570ded4ffe585febd9e1e47b2bbdc,0xac2fc56cc84ca1e6311f08cf1312f61ea2ae8e223326df9b0f0827713e05aa96fc834b77c56c07a737403,0x5daa323d70cd7ba99877b496b584012dee16aa643fc9ae47c82f152e4f9ee7248d82476d8fcdc5accabe1,0x2784362fd7b9ecb83d6dce88e263adc784eefd179a3832d6218288ad7d165ad57be6c3efdb0139101c08b,0x13800000007d00000000000000013a00000000000000000000000000000000000001340000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b4b432b30e693d9554bec56c54974abbb1b2ca3678d94]
private def quoData : Array Nat := #[0xb900fc0122010b00d80080014d00d901280082014f01320178010400e000d00134006200b8011600eb01f90179018a00dc01370128010d00180134013c010e01ae00f3,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x11e01030175017c028f00f0001200e1019002a3008901f701a901db01d0024a01e701b4018900f200f20208020d0192008c018002d0024501fe024c01f50028010c01b5,0x82004d002500190109000500c100430026009200880043004200d2004b009900f8006d00fb00af003600960091000a0045005900f7000d0031009000e6001000b000da,0x0,0x10000000000000000000000000000000000000000000000000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 6 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 6 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 6 (row i)) nn res quo word words_read
    (fun i => raw_fit 6 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M6R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M6R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x4e00000001f40000000000000000000000000000000000000000000000000000134000000004500000,0xd5dce289986c35267ebd95a3824df759dd3ef988c9a9ec85b0923da0a773c64c56d944a0ea4b7db79d477,0x4fc9a14c98dca0ee741d1ef775585f5f3b18d026b81f079cb2ae4bca39124cd4c4804d0bf052a0267ebbf,0xd79e4ccba0c16da96235c65617477cd57c06890e48c1397104aeb3d52453ea755b54ab575ea9cf378311e,0x13800000007d000000000015900000000000000000000000000006b000000000000000000000000000000,0x99d2bbc873caa295ca294aca04cad140a034b4bb515b309fe181ef672c688e0ad2fd9d7ec8d1283c3e8a2]
private def quoData : Array Nat := #[0x0,0x1bf01bc0212010801cd021d020d01f002f101be032603c201aa02bd027802df01b3028d01db0346029f020102640387035a013e02fc0284020a033d026401960101028b,0x69016c00d8018400ad0110017501d10138016c0001011400eb01f1002b00a600b20026016d01c3006e0031006c011300c401d20070007c008f002f01a4010900e40182,0x0,0x0,0x221009001a801de02c9013d028700f501f4022400be01a900be01ce0111016a005801b201e60131008400aa012b009f017201b40026014f02c5010f0173028101f60285]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 6 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 6 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 6 (row i)) nn res quo word words_read
    (fun i => raw_fit 6 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M6R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M6Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0x76000010d000087400012b0000d6800017100004f400008b00009040003340000e0c00019f00007fc00026600000280002f300005f0000006000075c0001b5000005c00000e00006fc00001f000002000026700001ac000090000089c0002f8000038c00023200000e400026a,0xc3400017b0000de80000af0000f0c0001e600003400003590000a640002cb000032400029d00009580000ca00004500001030000b44000170000051c0002e300000380003da0000da800009900006940003e20000f9000034300007b00003e400009940001d000002f40000e1,0x45c0003a000003e00003570000cd00000200000b840000360000d2c000327000047400039e0000f2c00029b0000a1c00009700001dc00010c00007240002140000ea4000021000049400038000003700000270000d5c000041000000000007300002180000db0000668000177,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e8400024a00005f00002f3,0x5000058000026700003980000000000000000000,0xc880001a60000654000000000000000000000000000000000000000000000,0xe7800005b00004c00001a600000000000000000000000000000000000000000000000000000000000000000,0xc8800016000006540000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4c000026700003980001ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xe7800005b00004c000013600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x16c000005000099c0001a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x16c000005000099c000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x12800002300005b80002d30000b8c000393000098800033400007340001890000bac000067000033400018a000025800018900009440000e300001cc0003c700003f80001f90000d5400030d0000ed40000ff0000e5800005f0000ebc00019e00001e400007b00002b80003dc,0xac00002fc000056c0000c800004c800021e000063000011f000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0002050000aa800016f0000c8000034b000077c0000560000c040003a70000374000003,0x5d80002a3000023c0001700000cd40003ba00009980000770000b4800016b000058400000100002dc0002e100006a800026400003fc00009a0000e440003c800002f00001520000e4c00039e0000e700002480000d8000024700006d80000fc0000dc40001ac0000ca80003e1,0x278000043000062c0003d70000b9c0002cb000083c00016d0000ce800008e00002600003ad0000c7800004e0000efc00011700009a000038300002d4000221000082800008a0000d7c00011600005ac0001570000be40002c30000efc0001b0000013800011000001c000008b,0x138000000000000000000000007d000000000000000000000000000000000000000000013a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013400000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800034300002b000030e00006900003d900005540000be0000c540002c5000049400034a0000bb800031b00002c8000236000078c000194,0x4e000000000000000000000001f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000134000000000000000000000000450000000000000,0xd5c0001ce000028800019800006c0000352000067c0002bd0000958000238000024c0001f7000059c0001d30000ef80001880000c9800029e0000c840001b000009200003da00000a40003730000c640000c500006d80001440000a0c0002a40000b7c0001b700009d4000077,0x4fc00009a000014c0000980000dc800020e0000e7400001d00001ec000377000055800005f00005f00003b100008d00000260000b800001f0000079c0000b20000ae40000bc0000a3800011200004cc00014c000048000004d00000bc00030500002a000002600007e80003bf,0xd780001e40000cc80003a00000c140002da00009600002350000c64000161000074400037c0000d540003c0000068800010e000048c00001300009700001040000ae800033d00005240000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0x138000000000000000000000007d00000000000000000000000000000015900000000000000000000000000000000000000000000000000000000000000000000000000006b000000000000000000000000000000000000000000000000000000000000000000000000000000,0x99c00012b0000bc80000730000ca800022900005c800022900004ac0000a000004c80002d1000040800020300004b40000bb00005140001b3000009c0003e1000081c0002f6000072c00006800008e00000ad00002fc00019d00007ec00008d000012800003c00003e80000a2]
def rd : Array Nat := #[0xa491aedc009c9a353c00a7485c0c00fb40000000000000000000000000000000000000000000000000001,0x444f0b4c005d7f0c30003c23873800aa00000000000000000000000000000000000000000000000000400,0x47217a64003b8efe1800591db184009680000000000000000000000000000000000000000000000100000,0x8857e5000624f1d900055d9d108000180000000000000000000000000000000000000000000040000000,0x82b6a38400f4837018006a7de748007180000000000000000000000000000000000000000010000000000,0x60f98f3000ddda77d8009ae4f77c003600000000000000000000000000000000000000004000000000000,0x3d2f30c002c258dbc00c135c29400e600000000000000000000000000000000000001000000000000000,0x41c3cc780085ae3d880002dc745c0053c0000000000000000000000000000000000400000000000000000,0xeea735a0006ffb54ac00e26837e400b880000000000000000000000000000000100000000000000000000,0xe71740380065ad480c00d1ad9a4c00c800000000000000000000000000000040000000000000000000000,0x7a80b3f00001deff0400758e88b4005000000000000000000000000000010000000000000000000000000,0xbac6161800326b89e400356c4a70002f40000000000000000000000004000000000000000000000000000,0xe2800000004a40000000001b5000000000000000000000000000001000000000000000000000000000000,0x5775db3000f7238ef000148e42e400f580000000000000000000400000000000000000000000000000000,0xe998a4dc00e27e332c0065660984008e40000000000000000100000000000000000000000000000000000,0x45cb12c800d46a0ea0008d93184000f080000000000000040000000000000000000000000000000000000,0x748c3a080074a0cfa4007746f6040016c0000000000010000000000000000000000000000000000000000,0xc605a368008054e3f800b80df0c0005980000000004000000000000000000000000000000000000000000,0x8a3919ec006f69429000fc19ece0001380000001000000000000000000000000000000000000000000000,0x6166872800ab5b7e8800321b26ac00f940000400000000000000000000000000000000000000000000000,0x65e60b04007347ef4c0080cfab3c00e880100000000000000000000000000000000000000000000000000,0x573d4038010000000000000000000000000000000000000000000000000000000,0x50dac2c00100000000000000000000000000000000000000000000000000000000000000000,0x16c0599c01000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x9cf7339bce9ef24df79f33f4b1a58125a7aa3e527522606947e9196ea9c6,0xa077b724881a66e1129e766c2d7798447c233966ea2dd6bcfa4ceea83983,0xee2d6204ce1042b7372d7846528edecec350710d71551d10fed71034980c,0xf262d2c24648134364700e0061225b1fdc8ce58db75ac419465c21d7227,0xb70557eb12f314823b9994f8e50adf38989a2d13592500ad6cc9f0e075e,0x776c865ab457320dfc619edc669c348284fa6d136ba7a74ae3fa9e225b93,0xb01e60d52045503e36aed1c97ebdca9f53fe3e3cea54e194780465ff77c7,0xa2d18588317b6fc4894a8f882710cf3f39d61d69f339427e39e6baaabc4c,0xae7022c054588b2a162b5d326bb63197cf56ac48414b4ab191ffc4ae783,0x34d57cd265fa3f0f5c16b150877cd5439de6d5d41c0b0b17d49b22f471e5,0x878c4ecd99916aeac4959446fc5691cea703357fd49d34d0727db7c6e5,0x1b6cecc0f386a561e376974c2dd5efa961354476d940637131e124cc778,0x3af0000000000000000000000000000000000000000000000000000000,0x664027b234c17ab17af16d5a712ba1ef68756c8f5d6fee416ecca08d1d11,0x87a4cbeae7c74b898d0cfa6d19aae5628c216fb1119ae6f57958f96e0e11,0xaa9291203e2d9380399584e173e3ff1add93a4d910a2da46e138baca794,0x34ad04ef05d38cf20b3322ad921799898ca684354007dab1af1257ee29be,0x94483942ab604453daed281ee469d82711ff1f851291b6e609ef1d88beb8,0x471bff8cc85cadd840775e385ef405077ef028c1e2227a60f48206f3c3ca,0xc3d5aef9966c5884fbba86c3811247b604f3392a86630d38647df8ed2e96,0x759c29ff9662baf44847e355c5db8e30c12970131a73221758e62b89c333,0x2980000000000000000000000,0x2b30000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M6Norm

namespace RectangularH3.BandCoordinate1522.M6Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M6Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0xdba0f130e450cd615e0112b11080e7212b10f290b310f6d0fbd12a40d0f0c9012070bf30dbf114e0e8b129812290bd3120a0f0c0ed50d540d6b118f0db40b950c150fff,0xb1b0bb40c2f0c5713460f830fb40c440e320bc0098a0e670c0c0ee10c2a0a210cf509b40d0610fd0bd60cf00eb00cae10710b3711440ae50c9c0a720a930a7508140b6e,0x711082d0c2409780ce909b409a10a3c0a2e06d0066a0b6d0a030a5d0819071b0b2907fa05fb0c0109af0bf70bdf06590eaa090a0a52077b09f0088806b4062205a908e3,0xaf9091c0c5e093f0e900bb50b850bec0d6a09c9088a0b0a0a5e0cbd080d098f0c4206740b3b0b77090e0d5c0ba608510f5e0d070d4c082f0a3e0c030af10a3207080917,0xc990d900f670c5212bc0e1c0dfa0b1d108e0df50a2510f10f9c10dd0da00c4e0e260a8e0d410e180ac40e500ecc08b70dbb0dfc0e730cf40cb110510cc70d1e08510bc9,0xbc00e5a0dac0d9412440e4e0cae0a6111830c8c0aef10910f8c0fbd0c9f0c040f0d0b180cc10e200e580e7c0ef3093c105a0db90c4a0bc60cfd0e850be00c3109cf0d1e]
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
    M6R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M6Norm.T0

namespace RectangularH3.BandCoordinate1522.M6Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M6Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xe200d2f0f4b0cef14850e4c0e240c2211540d300be511620e390e0d0ce80c6310890e6c0ccb12d00a640f180e960a4b0e210d6010670ea80fbf0f8309670c1b079b0a05,0xa690ca50c770c1b0f0d0c200c9d0cd60f8109df06b211210e6d0ca00ccb089f0dff0a4e0b290d0b0e640e3f0ceb0a350dce0a1f0d390a8d0a8c0a930abf09ce07bc081b,0x92709a50a100c5f11a50bd00d7e0acc0ec90c4a09b40d370ce40c350ab30a3f0b9f08a20a380e180913096f0cd70aec0bbb0a0b0f6b08c20d080cc0085108e305fa0a02,0xe1f0ef10d030fb8124110cf0e9c0cee11ab0c820a43114d107410260f2c0be40f670ca50dac0e9d0e3810fb0d310af913650e770f940cd40efc10a20d1b0d570b250b90,0xd450e660d5c0ef312960d940f870a63119e0de40a5e10e0113412160e650bc50ed80b480e2d0d950e190dc80d540afb11010e6d104f0aac0bbc0f2d0b6f0c770a490bc9,0xbd80a4a0d9c0b9b11dc0e010bb009d10ea40b6009900bbc0bc60c68084009990b1a06ca0b660cfb08330bf30cce086c0df60db30e840a200c310e4f0af00b0807e40a3f]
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
    M6R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M6Norm.T6

namespace RectangularH3.BandCoordinate1522.M6Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M6Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x4800000000000001d300000000000000000142000000000000000000000000000000000000000000000064000000000000000000000000000000000000000000000000,0xb830b1a0eae0d0a11f310ff0f6e0eb010ce0c9a09740edd0e1c0f380c9a09530f58095b0ba80eb00e4f0f81107a0c40130e0d6310ab0a0b0cc70e650bf109c909770d58,0x1134108610d012ce1a5914a712f10fb314c6113b0cbe146c13ef152c12fe0eb512060eed10891596111a138413ea1016164a111a16d50f3b125512960ed00e980d160fd6,0xd860a430d740b4f12240ec50e8e0c4c0efa0d5e0a9a0cd40c470ec00b4e0aef0ee30a450ca30d9c08fd0e420bed099610430dd60f200a560d0b0fcf0a690b2e083d0a74,0xbb809330aeb0a2e12f60f4d0e330b360e330e0409a30a3e0a4d0dec0a7a086f0d7208960bb10e85094f0d2e0dd00bef103b0c00100c08a70c200f210a91084e09370cf8,0xb780c180d390bba11a10d9e0e290c0c11ff0cd10ae20fac0ee512800bf70ba20d0707c10bca0de40c260e640eda093410790d3a0d6808c60b3d0e090c320aa809680d8d]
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
    M6R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M6Norm.T12

namespace RectangularH3.BandCoordinate1522.M6Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M6Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0xd7e0db60c2e0c1f112d0fc20dcc0b410df00aac09e20e700cb00f910c080c450d96099b0ff10e6c0abb0e620cb5097711c80eea0e6c0c410c430bf70da60e6b09b70aed,0xd9b0c4210b30ed914b40ec50f1c0d38117d0dcd0abd11f410d410c90c3c09be0ef609ef0b560f660f0f0f8d0f5c0a2711b00e7110dd09e30cb20ecc0a0c0ae208f40b9a,0xd180da10f7010dd1729134610330e3f14b710210d0b1366120211e60f590bd210e30b9a0d9f1183113d104513fd0cf612600ee711de0c50105511640d3a0cb40a891089,0x98000e003200330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3e000301a5012100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M6R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M6Norm.T18

namespace RectangularH3.BandCoordinate1522.M6Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 6 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M6R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M6R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M6R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M6R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M6R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M6R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M6R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M6R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M6Norm


namespace RectangularH3.BandCoordinate1522.M6Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 1)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 1) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 1) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 1) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 1) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M6Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M6Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark6_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 6) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 6 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark6_arm_containment1552
end RectangularH3.BandCoordinate1522
