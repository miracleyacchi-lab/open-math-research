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
namespace M3R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0xbf308054a951914995a590e16098dc088f87d2605960c2da26751d83c5ab5229d9083a864b8933b8aebd3,0xa6a7d9ce978f52f12ab2b95b44bfacdf3791cfc6993f04a5ea61d35710d4c3fcf5d298c3eb176e02d02de,0xd94d81d440f201b078532893403719644176b8e3d9a0179343be450f6a654b0977cb5d422894145bba178,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe852f0cb5e,0x2db0598a5440000000,0xb997494000000000000000000]
private def quoData : Array Nat := #[0x414043405c0027205b5016b03ac05f90590050f0301070305fa04ac052c04f5058b039d073905230784066e06cb078304f8049b063904e6009c07210863040f06520601,0x452041505fb0704079f061f050003b306fb089303e5075404be094105b00816041305a905ec06cc027303c8059905be057a075c068306390802063507840434046707c1,0x3b903cf01a1027f0404029405370432046d0286050e053102bc03d601d602950468039f02110483026805c7037f041c029f015b04b70459044b03bc019302a302320435,0x100000000,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 3 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 3 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 3 (row i)) nn res quo word words_read
    (fun i => raw_fit 3 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M3R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M3R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0x7de6b72d740000000000000000000000000,0xb98169400100000000000000000000000000000000000,0x72d8a547c7000000000000000000000000000000000000000000000,0x7de6b72edf0000000000000000000000000000000000000000000000000000000,0x9aedb6297400000000000000000000000000000000000000000000000000000000000000000,0x9aedb62801000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 3 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 3 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 3 (row i)) nn res quo word words_read
    (fun i => raw_fit 3 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M3R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M3R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x93173f9ae4a62463100df25fab9214b237a3b0112d9e8e309eedca99746054503d3af18044862421bf8f1,0xac2fc56cc84ca1e630ca08cf1312f61ea2ae8e223326df9b0f0827713f03aaad4c834b77c56c07a737403,0x1d3a4d28d329c1b28cdee35c60946abd4910a86415c14153875dc41dca7ed8bceaec6b9fe29e2e8bdb137,0x34c2005c5da07ce51e54c0c71e8c5817edabc33aba853778b9e7e515bfb2d10d17cf9deee7433a91abb36,0x6a4000000067c000000000000001cb000000000000000000000000000000000000035a0000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b4a732b30e693d9554bec56c54974a48f1b2ca368ad94]
private def quoData : Array Nat := #[0x1df025a02ce02ac0211012a0315021302dc013e031702d103af02660231020402cf00e401dc0273025704cd038b03d3023802fc02b70291003a02f60321029a0423022a,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8601b502ae00a802d300f2001101dd021a0332007c0316016c0190015d01d5028f016b029501900253015f02860277005d012a0340021e00e902e60333005501cd0271,0x15500ca0062004402b8000e01fb00b00065017f016400b200af022600c60191028b0120029201cc008e0189017e001a00b500ea028900230082017a025b002a01cd023b,0x0,0x10000000000000000000000000000000000000000000100000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 3 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 3 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 3 (row i)) nn res quo word words_read
    (fun i => raw_fit 3 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M3R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M3R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0x1a9000000019f000000000000000000000000000000000000000000000000000035a000000008d00000,0x3c0251a6d96336a30721b0b4d1370a4d15ccc40830d3b992cdbc6c80371d9dcc267c4e499bb90f1c8189d,0x3ca76227027a7596051077823b24d3692795d6c9e85d451510228cdaa552aa3b2c5be3416e2899acf4204,0xd79e4ccba0c16da96235c65612d77cf9bc06890e48c1397104aeb3d91c53ea755b54ab575ea9cf378311e,0x6a4000000067c00000000003d000000000000000000000000000169000000000000000000000000000000,0xc439d1e22597d1a4e4925f4ce1179e03ebf25ba3eb83f475798118da8749035c900b2973a4375e8b4fab0]
private def quoData : Array Nat := #[0x0,0x39302dc01e401d8022c01fe038403f6044701b103e7053303bd02f203d7038b02a8039c0296044e047f04b803b90532044b023203eb03ee0273049b02b2029b01c40385,0x2700860050008f00400064008a00ac0073008700000066005700b80010003d0042000e008700a70029001200280066004900ac0029002d00350011009b00620054008f,0x0,0x0,0x27f00b400cd010f02d300ab026601f0017a01d8009b015d00680243009500f800c101d80201011f0093016f00a200ae020d00a7001e0183029f007400f50286010f0212]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 3 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 3 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 3 (row i)) nn res quo word words_read
    (fun i => raw_fit 3 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M3R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M3Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0xbf000030800000540000a9000051800011400009940001a5000090c00021600000980000dc00000880000f800007d0000260000059400020c00002d800022600007500001d800003c40001ab000052000029d000090800003a00008640000b800009300003b80000ae80003d3,0xa6800027d00009cc00029700008f400012f00001280002b20000b940001b400004bc0003ac0000df000037900001cc0003c600009900003f000004a40001ea000061c00013500007100000d40000c3c0003cf00005d00002980000c3c0002b1000076c0002020000d000002de,0xd940000d800001d40000400000f2000001b000007800005300002880001340000034000319000064400001700006b80000e30000d9800020100007900003430000be40000500000f6800026500004b000009700007c800035d0000420000289000041400005b0000ba0000178,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e8400012f00000c800035e,0x2db000005800018a00005440000000000000000000,0xb980001740000940000000000000000000000000000000000000000000000,0x7dc00026b000072c00017400000000000000000000000000000000000000000000000000000000000000000,0xb9800001600009400000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x72c00018a00005440003c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x7dc00026b000072c0002df00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9ac0002db00006280001740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9ac0002db0000628000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9300001730000f980002e40000a60000246000031000000d0000f240001fa0000b900002140000b2000037a00003b000001100002d80001e80000e3000009e0000edc0000a9000097400006000005440001030000d380002f1000080400004800006240000210000bf80000f1,0xac00002fc000056c0000c800004c800021e00006300000ca000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0003030000aa80002d40000c8000034b000077c0000560000c040003a70000374000003,0x1d00003a40000d280000d3000029c00001b000028c0000de0000e340001c6000009400006a0000bd400009100000a8000064000015c000014000015000038700005dc0000410000dc800027e0000d880003ce0000aec00006b00009fc0002290000e2c00028b0000db0000137,0x34c000020000005c00005d0000a040003ce000051c0002540000c0c0000710000e8c000058000017c0002da0000bc000033a0000ba800005300007780000b90000e7c00025100005bc0003b20000d100000d100007cc00039d0000eec00027400003380002910000ab8000336,0x6a40000000000000000000000067c0000000000000000000000000000000000000000001cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035a00000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800027300002b000030e00006900003d900005540000be0000c540002c5000049400034a000048c00031b00002c800023600008ac000194,0x1a90000000000000000000000019f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035a0000000000000000000000008d0000000000000,0x3c000002500001a40002d9000063000036a00003040003210000b0800034d000013400030a00004d000015c0000cc4000008000030c00013b00009900002cd0000bc40002c8000003400031d00009dc0000c2000067c00004e00004980001bb000090c00031c000081800009d,0x3c8000276000022400030200007a4000359000060400011000007780000230000b240000d3000069000027900005d40002c90000e840001d4000051400011000002280000cd0000aa40001520000aa00003b20000c580003e300004140002e200008980001ac0000f40000204,0xd780001e40000cc80003a00000c140002da00009600002350000c6400016100002d400037c0000f980003c0000068800010e000048c00001300009700001040000ae800033d000091c0000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0x6a40000000000000000000000067c0000000000000000000000000000003d000000000000000000000000000000000000000000000000000000000000000000000000000169000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc4000039d00001e0000225000097c00011a00004e400009200005f40000ce000011400039e000003c0002bf00002580003a30000eb800003f0000474000179000081000018d0000a8400034900000340001c900000080003290000738000243000075c00028b00004f80002b0]
def rd : Array Nat := #[0x62a5fc74002fa9c67c00f9f2b8bc0058c0000000000000000000000000000000000000000000000000001,0x39b644c400bd741d4c0077a4496800d700000000000000000000000000000000000000000000000000400,0x456d117800a0e638b400e7e4101c00b540000000000000000000000000000000000000000000000100000,0x2e11469800c299cac800bea44b3c00b140000000000000000000000000000000000000000000040000000,0xf6c7e17800029f4c10008d1f6b1c0016c0000000000000000000000000000000000000000010000000000,0x1d9d0e1400ce3e3208003e881e8400a2c0000000000000000000000000000000000000004000000000000,0xd20310a400690e309c00728c633c00f2c0000000000000000000000000000000000001000000000000000,0x743393400733e54c000ed626b8c000980000000000000000000000000000000000400000000000000000,0xf9f9db08009f7655bc00afc8e20c006b40000000000000000000000000000000100000000000000000000,0x9b765d3800eb308698008cf16fa40072c0000000000000000000000000000040000000000000000000000,0xe00dfa8400756af4bc00657dbe7c000ac0000000000000000000000000010000000000000000000000000,0xd7e5b2640038d4404800a639bec400ef80000000000000000000000004000000000000000000000000000,0x89400000001540000000000cf000000000000000000000000000001000000000000000000000000000000,0x79ab1cdc0036075eb400e70ad6e00019c0000000000000000000400000000000000000000000000000000,0x81dde37800c07d9ec8000c03489800b300000000000000000100000000000000000000000000000000000,0x89ee888000f88563c00be5634b8003080000000000000040000000000000000000000000000000000000,0x84bb101c0044245a8800aa23c490000900000000000010000000000000000000000000000000000000000,0x1e50c7b8008a140aac007e34ad78006380000000004000000000000000000000000000000000000000000,0x7ffb2f1000c40bd968000ed6804c004100000001000000000000000000000000000000000000000000000,0x52d7b55800363ad260007d69c5ac004d40000400000000000000000000000000000000000000000000000,0x7096695c009b70c960001c461d8c00b0c0100000000000000000000000000000000000000000000000000,0x572a7748010000000000000000000000000000000000000000000000000000000,0x8622eac80100000000000000000000000000000000000000000000000000000000000000000,0x9aedb62801000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0xac6d1141a074e1dc64d30a1c0e81470e17ddf2ca5e21f629a4c32d9096be,0xc28ba52178365193e5792b9dd204f6cbbc11b9e3ea84d298a8048f21d19,0x9e01df4f88bd45483e6dccf518da5d8b2d0882323cabe3905444fdbade18,0xf45ab8a835e7f0969a4944d4a423ba7297d9b02926ec1cc0f27f595b8786,0x174e7833587d3c4d81cb33da34cd63cea781f79e3c02f3c92b741be01cbd,0x15d0129f257dd118678896caa03a68cdd1545eac149faf2dc291770f03b0,0x5fd1942ba39b2654c55a00eea2841192aa715d4bcb9b3641d2e77a7391ab,0x5ca3ab1b60539a4d418d02466351b1e60cc613e993447a7a5f0062cbe187,0xd945a9a36c6df1472919465ec011232d06831deb2d6eae1032495752dc2d,0xfbee7a163e16a863196906bdf420c206fc0d1fb27d1db4b8b068aab13567,0xf641eb26c495f31c01c2ee2fcca320c08577f26772cfa8e40f3f9ad7fb24,0x356775399f1abd2fc39c18f8d824c6e6941c21f289bbaced1b9884f46745,0x1c20000000000000000000000000000000000000000000000000000000,0xb0314883735e59b74b42039cb97aacdc2e4320be9b5b5a62056b595901c7,0xeaa97d6386edc0b373af934afbdfbe863a8e8a9194dfd53a530c0130f06a,0xaa80c94fc1521c8959f0f392aa5c5eb3a38ee2a625389cdd313b97dc0cdc,0x5805e8509f7cd46a3c089ab1b4b8deebf1c994fa6f37cce0729095886880,0xda368789a8a2dea4667011ac4e43edf16266cb3fcf2ec6dc350d949f2277,0x6c478c8c08fc85e1bb8387c0b9a360e96c7776fbea258ec6a6407527b4,0x170ce80e1502fd2ab5ec48f96dfe2d87ad89c8f2d33983ab2b289839295,0x6140a411ec32e1915966f2b6961606e46230e55c2a5617d31f183221219,0xc240000000000000000000000,0x32b0000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M3Norm

namespace RectangularH3.BandCoordinate1522.M3Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M3Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0xe58119b09920afa0d4d0b2f084109580e130a1a073c118f0b460c4b0bc40ea60e9709940c1e0e3d0cf10f0c0db90cc50f010ef50c84113f099b0bdf0e8d0e9e0ce10bb1,0xbb90ffb0bbe0ab80d010eed09b80b390dd3076d070f0bbd0cfe0ddf0bbc0d9c0ae707130adc0c6e0c170ed80c150bfd133a105e0ea80ea30a6a0d2a0e240f2d0d18099a,0x13df14bb0ff2114e14d6132d0c650ea916190d1d0bf3157811f614be0f2b12a713600cc11069120514de1189143b122116af154b13a414ec109814081259141f16bf106b,0x11aa12aa0db20f0110110ed709c20c3613510d1d085614250d4211200b1d0d600e370abe0d590d92126310120eeb0db11189107d0eeb113d0d210e490f3010a910460e83,0xb8f0fdd0abb0b650bc90d4007df08ee0c12063607420afb0c3c0bfe09480c180bc00745096a0a7a0a770b2e0af2081b0e590cf30b7c0fe207840c540b060b6f0c7708a0,0xfe210ad0c690cca0f2e0d3309080bd110f509d109bd0f530e2d10580b6b10710fde0c630b020ca6102e0d380f020b7712c410a10f9911cb0c6910da0d500d6f11f50f65]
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
    M3R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M3Norm.T0

namespace RectangularH3.BandCoordinate1522.M3Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M3Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xbfa108d0a230b010ce50bd007890a5c0d6307e505160df40c730b1b09a20b860fdf07b50a880c810c5a0b720f340ade0f4f0ecd0bc10f0e08520d6c0e530c2f0dea0bab,0x100f10600b1c0d170da80b41079208840cda07a807df0e050d2d0e1608580efa0e520a6d0a720b010ae90b4d0b5e07fd0f250f560d1510dc091b0e350adf0bff0e980a0a,0xa780df508ce0bc20b310b71069d07ac0c9d065806d40c4b0aca0c8907780bfa0cdf05d20868095c0c490b380d650a720e960dc20bb30ef508540c430a960b670c9e09b3,0xcc60fcc09e60a0d0e530b3f086a07f90ddf08bb05a90f140c200c8f08230d920d61058d09380b5b0b9c0aa80f100b120cca0e590b280dfc08ee0c220ced0c5c0cd20a56,0x1451183a0fad10fe120612a80bfd0d3115db0c830cab14430fee14fe0f28142d13840c9210f31168136a118011b3120316a715a313c417941149121d121b15b415781111,0xd7414890d350a5f0a3e0a31092509200e9a089507270cb00be60c1708190ca90bff084c08fb0c550b6e0ec50cd009e4110410e70cea0e9b09860d720d340e330cc70b21]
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
    M3R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M3Norm.T6

namespace RectangularH3.BandCoordinate1522.M3Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M3Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0xbd00000000000000b90000000000000000001b0000000000000000000000000000000000000000000000a1000000000000000000000000000000000000000000000000,0x112613730e0d0e100fcf0e430a220a270f2808ea07fb10270d0c104609bd0d680f650a560d290c790d430d9d0e840b3d10d911830f0311f90ae70f580ed70e520f8a0bd3,0xf8e0e980c710f1510e812be0b720aa4111b0b1c0b4c11dd0bb8132f0cdb0dfa0e3008020fa40ad70f3b0ed10c560dd30fb90e700f2f11710b7f0f4b0e1d0f630edf09eb,0xf1711cf0af00d2b0f49105809c40bca107809200baa11640ca311650c0b128e10840a330bcf0c720ec70f4d0ea80eab139211e30f27143b0d2410800d61102d10490d75,0xc6910300bd80aea0ca30c70072a0b260f8708c407b30e800c7e0c0508d40b8a0c8d07410a210ba00e200de30d6d0b9311c60ecd0c4b0d080aa70b770c380d090cf50ac0,0x142515260f940ec410fb0ef00a080aad11cf0c4e087713050ed912c60bee109a0f310c750fee0f0c0fe10eea0f120e91113b127a10a611cd0e030e610fea112611b10c5d]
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
    M3R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M3Norm.T12

namespace RectangularH3.BandCoordinate1522.M3Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M3Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0xa020c31088807b90a080add078808b20cd4076407040a6b09df0b8907d50bda0ad105d008c606290ad20bb808ec06260b870a6008b90c5507d708c709870a0909420a66,0xeb60f2c0e3f0ba60f1410670a8c0b37110e099f09950e700c96106b0b0a0a3f0a65073a0caa08bb10040f350cb309cd10a10d7e0e4b0fcc0b0a0c340d710d3e0d190b71,0xb6310610c930c0f0a720d0408540b880ff8091b07070de90db30e080bf90c0c0c5d07450cc40bdc0dea0fcf0c2a0ad7112b0ec20c530d710a120b6b0ee50f310c8d0b09,0x18301dc016102360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1f1024b013c012b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M3R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M3Norm.T18

namespace RectangularH3.BandCoordinate1522.M3Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 3 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M3R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M3R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M3R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M3R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M3R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M3R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M3R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M3R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M3Norm


namespace RectangularH3.BandCoordinate1522.M3Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inl 3)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inl 3) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inl 3) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inl 3) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inl 3) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M3Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M3Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark3_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 3) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 3 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark3_arm_containment1552
end RectangularH3.BandCoordinate1522
