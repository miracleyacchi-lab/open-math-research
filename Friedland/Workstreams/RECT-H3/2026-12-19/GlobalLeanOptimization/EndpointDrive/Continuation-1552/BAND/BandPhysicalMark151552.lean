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
namespace M15R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0x53bcf2548d1269fb7b4f2669baa352f7bb52f9c8aa98439cf9cd4d98caf5dd2f805f31a564e3ecca8cfb5,0x43c8b8146c085c71fed160651e22a5dd24c0eecf50f2125e29e225d4458b30caee38177d087d745e45e39,0xf1f20a6a542138ede431bf3ac5f2ab5f887e8034703ba3e8bc1c850e4989296084a2e659d7753025c7328,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe8639e3ac0,0x3e5dcaca2cc0000000,0xb82c47f000000000000000000]
private def quoData : Array Nat := #[0x37a0299035a0206032800c8030f042903c2027c0249046904b4033d0420037f0316028f048003860537052b0488055304680396036a036d00520495052c038b043f03b5,0x2bd0379050304df05150505049103680589062a033e05e502f8072e0398058102b403be04da06130248019203c804b504b80577042903ec0537043f062803d203840636,0x3570381017402590386026504a203bc041b023a04af04c3028f034c01b4026203fc034401c9040a02430537032f03d202460130046b03f803ec038a0166022f01ea03b3,0x100000000,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 15 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 15 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 15 (row i)) nn res quo word words_read
    (fun i => raw_fit 15 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M15R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M15R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0x65625d8ac40000000000000000000000000,0xb83727f00100000000000000000000000000000000000,0xd8aca2cd4d000000000000000000000000000000000000000000000,0x65625d8ad70000000000000000000000000000000000000000000000000000000,0x897e5b2ac400000000000000000000000000000000000000000000000000000000000000000,0x897e5b2801000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 15 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 15 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 15 (row i)) nn res quo word words_read
    (fun i => raw_fit 15 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M15R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M15R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x76dcac76b252af07664e99df9d4a4eb64e832750400e230faa63dfe85558a9af75d823ad07aeeac0b6853,0xac2fc56cc84ca1e6314a08cf1312f61ea2ae8e223326df9b0f0827713c59aabeac834b77c56c07a737403,0xba4f1faecf6355d6f49293ca3ec7c69432fb491740c2652f47fb84e50706b0dc7649092c42a2e17d61907,0xd783b224cbd0fd0304d85f56ea939782990b9a41e9a728daef098f281e2226a1f602d875113a35686f5cf,0xd58000000087c0000000000000039f00000000000000000000000000000000000002d00000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b49052b30e693d9554bec56c54974a2671b2ca36b5594]
private def quoData : Array Nat := #[0x22202c703430310026b016503a8026d0354017403ac0359044202da02890257035b0111021e02f902b005a0042d04710289037b033d0301004503740399030704d2029e,0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000,0x1cf026b039d0261052b01d700230256036505810103048a03180371034204300421032603a9023d02b6038e044f03a200f502b905c60457033704de049c006b028603cd,0x18200e5006f004d03150010023f00c8007301b2019400c900c6027000e101c702e2014602ea020900a201be01b1001e00ce010902e00028009401ad02ab0030020b0288,0x0,0x10000000000000000000000000000000000000000000100000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 15 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 15 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 15 (row i)) nn res quo word words_read
    (fun i => raw_fit 15 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M15R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M15R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x356000000021f00000000000000000000000000000000000000000000000000002d0000000013700000,0x566755b11e31423a72cf55aef32cdf6301b2f1b2b434c6537284fcbdad5e5deeb995fe1db477986973d0c,0xb7c3b41cc29151c21b47f2841e2b322c7929610eceae3ef09b2ce45ba097a4eb99a06e6a1401814961c9b,0xd79e4ccba0c16da96235c656152f7c727c06890e48c1397104aeb3de3853ea755b54ab575ea9cf378311e,0xd58000000087c0000000000d30000000000000000000000000002b0000000000000000000000000000000,0x55d9987736ca4cc6865fac83a48d055564eac794484704f1793a3d1cf8f974ca664085859de880f5acd00]
private def quoData : Array Nat := #[0x0,0x48f041703ee028603c0040e04ec050e0695035f069e083e048d057b05b0060703eb05a50416070a064c059e058007f007240306066905cc043d072e04dd03be02710594,0xa302370150025c010e01a8024602d301e50238000101ad016e0306004301020114003b023802be00ac004c00a801ac013102d500ae00c100de004a028e019c0163025a,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x463013002b303230576021004da027b038303fe015d030f013d03cf01c7027b00ee036703c50249010c01c701f20140033302ab004502af055001b0028504e6034304a3]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 15 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 15 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 15 (row i)) nn res quo word words_read
    (fun i => raw_fit 15 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M15R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M15Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0x5380003cf000025400008d000012400029f0000b7800034f000026400029b0000aa00003520000f780003b500002f80001c80000aa8000184000039c0000f90000cd40000d900008c80002f50000dd00002f8000005c0003310000a5400024e00003ec0000ca00008cc0003b5,0x43c00008b000081400006c00000840001c700001fc0002d100006040002510000e200002a50000dd000024c00000ec0002cf000050c000321000025c0002290000e2000025d000044400018b000030c0000ae0000e3800001700007d00000870000d7400005e000045c000239,0xf1c0003200000a68000254000021000038e0000de40000310000bf00003ac00005f00002ab00005f80000870000e8000003400007000003ba00003e80000bc00001c80000500000e48000189000029400020800004a00002e6000059c00017700005300000250000c70000328,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e840002390000e380002c0,0x3e50000dc80002ca00002cc0000000000000000000,0xb800002c400007f0000000000000000000000000000000000000000000000,0x6540002250000d880002c400000000000000000000000000000000000000000000000000000000000000000,0xb8000037200007f00000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xd880002ca00002cc00014d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6540002250000d880002d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8940003e50000b280002c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8940003e50000b28000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x76c0001ca0000c740002b200005280002f0000076400024e000099c0001f90000d4800024e0000b640000e8000032400035000004000000e2000030c0003aa000063c0001fe00008540001580000a980002f700005d80000230000ad000007a0000ee80002c00000b68000053,0xac00002fc000056c0000c800004c800021e000063000014a000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0000590000aa80003ea0000c8000034b000077c0000560000c040003a70000374000003,0xba40000f10000fac0002cf000063400015d00006f4000092000093c0000a30000ec40003c6000094000032f0000b48000117000040c000026000052c0003470000fb800004e00005040003060000b0c0001c7000064800010900002c400002a00002e000017d0000618000107,0xd7800003b00002240000cb0000d0c0003d000003040000d800005f400016e0000a9000039700008280001900000b980002410000e9800027200008d80002ef00000980000f2000081c000222000026800021f00006000002d800007500001130000a3400016800006f40001cf,0xd580000000000000000000000087c00000000000000000000000000000000000000000039f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d000000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800010500002b000030e00006900003d900005540000be0000c540002c5000049400034a000026400031b00002c80002360000b54000194,0x3560000000000000000000000021f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000001370000000000000,0x56400027500005b000011e00003140000230000a700002cf00005580002ef000032c0000df000063000001b00002f00001b20000b4000034c0000650000372000084c0003cb0000dac00015e00005dc0002eb00009940001fe00001d80003470000798000069000073c00010c,0xb7c00003b000041c0000c2000091400011c00002180003470000f280000410000e2800033200002c4000392000096000010e0000ce80002e30000ef000009b00002cc0002450000ba00000970000a4c0002b900009a000006e00006a00001400000180000149000061c00009b,0xd780001e40000cc80003a00000c140002da00009600002350000c64000161000052c00037c00007240003c0000068800010e000048c00001300009700001040000ae800033d0000e380000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0xd580000000000000000000000087c000000000000000000000000000000d30000000000000000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000000000000000000000,0x55c00019900008740003360000ca40000cc000068400025f0000ac800003a000048c000105000055400024e0000ac4000394000048400007000004f000017900003a00003d10000cf80000f9000074c0000a6000064000008500008580001de00008800000f50000acc000100]
def rd : Array Nat := #[0xd8ad51bc00958ec144009f02dc8800f700000000000000000000000000000000000000000000000000001,0xe065c6c008e66ebc000e3339cbc0061c0000000000000000000000000000000000000000000000000400,0xe9eefb6800016daf0c00042f3768004800000000000000000000000000000000000000000000000100000,0x56e012780057c268880000cfc0d0008e00000000000000000000000000000000000000000000040000000,0x52dc5268006576ff500088432dbc00b500000000000000000000000000000000000000000010000000000,0x79abe31800872bca9800bfde9c7c002280000000000000000000000000000000000000004000000000000,0x762b201c0027c36bd4004cf22230007840000000000000000000000000000000000001000000000000000,0xbaa5901400600672f000a9229ee40054c0000000000000000000000000000000000400000000000000000,0x9bdc36d0003fe367f80096241264002140000000000000000000000000000000100000000000000000000,0xa7262c8000de025430005f8a08ac000000000000000000000000000000000040000000000000000000000,0xe1c622000bd6a79700029078e70002f00000000000000000000000000010000000000000000000000000,0xb907751000564d17cc00afb1eabc00b000000000000000000000000004000000000000000000000000000,0x9c80000000d3c00000000025e000000000000000000000000000001000000000000000000000000000000,0x437197c400bffe0eac00b6d9949800be80000000000000000000400000000000000000000000000000000,0xa3ebb96000ebbc68ac003ae18d4000ed00000000000000000100000000000000000000000000000000000,0x50e9ace800805e3ed400e8895de8008780000000000000040000000000000000000000000000000000000,0x22467d4000c57a7da4001bb15780002c80000000000010000000000000000000000000000000000000000,0xe4761b300093dfc730006bd6043000d6c0000000004000000000000000000000000000000000000000000,0xbd74f4cc00ceb166b8007e52c37c002780000001000000000000000000000000000000000000000000000,0x3006c5240092d73c5c003ce9e7ec00b700000400000000000000000000000000000000000000000000000,0x6c285f80046e149f40052f72850009bc0100000000000000000000000000000000000000000000000000,0x888cab78010000000000000000000000000000000000000000000000000000000,0x7d4ab6900100000000000000000000000000000000000000000000000000000000000000000,0x897e5b2801000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x8c6c0f355a6e3ad8176d666ce8a5f6dea3643076aec35b30240b31af5470,0xa28766dee3f8833fc117417bb61b21a51b2fa1f9b99b34d8d54cfd320e0e,0x2d22593a3edda731c73b75916fc01f173a4587d425159b3c3856e1f182da,0x34f211b2b2a945214d0bdccf58d357981485075b83081ab3299f1c9c14a6,0xbaf779c3d87d91c837ea95e9ff66b4ae5b86cf8c3ab429bc079c655db418,0x17d143cebddfed3a457170e1fc2efba93e8cd82a968e3d87af0b519ec072,0xa9dfb96125b6bc8f2a9ecd0a32ab107e3d684b7e10771d923a87606d0407,0x46a3b693ec361a6582d1d2caff80e008ea3458ff902eaf0d8bd83f03f470,0x8e0a83667a79d3a46914a378705eb58c72f95b4be1bb6e4a786f78e7b56b,0x4042ac845a08d3268abd75222d8e622ac843182cfb7eedd302032e7650f8,0x436e709a11e44515bb63dde776a97071c41e4c3a78ce21727a4111c39399,0x8ee67df24bad16a87af1f411f371931b72b3f650d9d57b3721afc308feea,0x160000000000000000000000000000000000000000000000000000000,0x8b13cf4121ba8c16bd925f6019b68568c5d6eed3a74a7bf6f72320aa38c6,0xe5fb5c26e9334bb1986546e88576c975d5d47e831448607d14e0036bdd83,0x3f0a01c04930460f5bc61465dd8b8ecfdb4fb6aa7365818f75b27703153e,0x23d24ea36e24841ad4dc988520832face54479a8dad644b04c5893a185ba,0x18fc0413522aaad098c37d398cc8264daeae75f998913a58d08fab99dcec,0xf56d0772c943b384fcbe5f514473a7b3839da7bd38612cc2f9e8e2cd8726,0xcb8b2930f1177be7c965a4992bd4f23a78e8c03b31188f43c75bcc0b6299,0xed3e4db638d81482d3766d2409cb1110927014c471fb5ccd96e9d406817f,0x6180000000000000000000000,0xee0000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M15Norm

namespace RectangularH3.BandCoordinate1522.M15Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M15Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0x14d0132515120dfa0da112430f680e2c0f2f0c0d100d12eb0e1111b40d2f0d250da50eac0c7f0ee90d25115c0fba09181072119910040cec0a970bcd0e7c0c2c0dd309ea,0x14461465145e10b50d451031111f10c413590e9d149c16c0118d11760f720f6a125e10890e2711ed0ef9137815200c5c137b14c60e100f060c0f0e7c0e310c46123c0c01,0xf860f6e0d0c08dc0b8810480f640e820b350b080b7a11170de112680d260adf0ca30c670c970b8709bc0f020efe084b0f70120d0c5c0dea08c60b7b0b490a640b3908f5,0x11370d330e96097b0b600e420ab20e290da90bc10f42123c104f0f3f0caa0e2d0ed10ef20c610e1e0a1710190eb608570e2810d10d6c0ca10cdb0a530fb609d20ce9092a,0x172b128316f00f6f105611e60fd9120613230cd7137517ca130717e611c211f010660fcf104211c20f0017e615770bc613ff156a12300ce00cbc0d0a12350eb911030af2,0x108d10940fd70a420b9610ea0d660ff20d7b0bef11f3127d0cc80d2e0ab00d210e4e0f920c92106c0bd810570d9e08f90fdb12540fc60fd70ce80c730e490b550bf807db]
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
    M15R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M15Norm.T0

namespace RectangularH3.BandCoordinate1522.M15Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M15Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0x117512ab125a0e1b0ebc13330f111106102c0c2410571279122210f10c0710840ec20c860a610ffb0d51157b13d00a9a10d412390ec60f9a0c380e72106b0c3a0ff20aa2,0x12550eb70f260b3d0d6711b80dc40e550fa70aa60dc014640ccf115e106e0be210240f9d0f7a0c0109421175127908e110f013a40e030f070b350b3c0e4d0c1d0e5e0a5f,0x10db0eed11060cbf0c1f11210e490eac10610c1f11b713ba111810960df30d620ff20ef70bb40db60d7f0f2513700cba0ffc10d70ca60d0f0c280b180d3209050ebf0aec,0xec20cfb0f1e0b3709270e300bf9091a0b0809170c340ff30aa80de90bc20a220b9e0c9a0b900c410a970d120eba09e20ec7105a0c920db70b930a9e0c660af10b1707a5,0x10830e290e6909020a910c040c980cba0c540c7610b112e00d420f9c0b370ba80f6e0d6f0b560dfa0b350ea60e630a9e0d600f6009fa0ea30b6e0da80b8a08730c3109fc,0x10ff0f3410450cd30f6011ac0efd12990f7c0b450fec1462122c14b70c680f7c12800e560dfd0e6a0e2313fe12ba0a3512c613440df10f640da90f980fdd0c100f4d0bb8]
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
    M15R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M15Norm.T6

namespace RectangularH3.BandCoordinate1522.M15Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M15Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x12000000000000000b0000000000000000000400000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000,0x11230f1c11170d5a0b880dbc0cf70d480e690bb70ef412200f6b10b80c970de40d7b0da50c7a0ee10c701126100d089c10c912350f3b0d6e0ca10cda0efb0b8e0d7a08db,0x114b0e0410ff0d8d0e050dd70b0610c4109809c3100b13fd116813590d0f0f6d0c8109420be90cc00df6136110bf086010a70f290c95089c0bd308ef0fcb0bf20e9509b2,0xf83132013ce0ce608bf0e040e530be90df00b710f8512df0f6c10030c860d0d0c410b380a1f0e1a0b280f250eb609180f1a1007099e0f840be90d0a0db80bac0e9c0984,0xf9f0d770dc60b440c120e760aff0db50ddd084a0db010460cfb0e55096b0ae00ec40b4f0b8c0a7509a30e610f35073a0ed30f7809cf08bf0919095e0ad70a680c9b082a,0x11d20d610d9209180bbd0fe00b440c9f0e090b1a106514a80cfc100a0e2d0a100d050d8f0d090b1e0aa70da10d2d089d0e350f720c9c0c20090906c00b6f09e10aea08fd]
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
    M15R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M15Norm.T12

namespace RectangularH3.BandCoordinate1522.M15Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M15Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0x129a14bc12ad0e6b0ce910e10cf6120c12e60e1a13e01747154d14c60e5b11ef0faf0d230c540e1a0f32150214b60b2d13fc13670e620f6f0fb30ccc11ee0cbf11b10d1e,0xe2e10580dc20b270ca111f50ce70f330c8509870ed712840d8e10040bf00d790c290a500b010cb60bd70fa60e48094110ec10db0d6d10f40d9e0bfa0e280bc40c7e09cd,0x134f10a914400fb20f8d0fd60fd31218118b0c010f1a14de10fe14fb0f52106c101a0d4b0ed410110fc7186316e50bb014e5152d0fdf0d180d2c0e63122d0dfa112b0aee,0x9c00d4014e01190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8100eb00a800a700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M15R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M15Norm.T18

namespace RectangularH3.BandCoordinate1522.M15Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 15 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M15R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M15R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M15R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M15R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M15R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M15R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M15R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M15R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M15Norm


namespace RectangularH3.BandCoordinate1522.M15Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 10)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 10) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 10) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 10) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 10) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M15Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M15Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark15_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 15) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 15 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark15_arm_containment1552
end RectangularH3.BandCoordinate1522
