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
namespace M4R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0xc1b5e13355de910d5bcc6e227acae1f52d96e6a715ec9d468db3a1162d7ea45653689efab00a129d1e24e,0x9cf1eebb8ff5ee8c3274f3607b9b3a0957402c944a3dfddab2e78737ea79fa82bee65b20b3331b355b237,0xac7813bd65e292456d345dbe9b38612e2c1f21999014687fcbc26d431c97ab1e01005fafc07dacb9c3b64,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe84de82732,0x28a7b7c94940000000,0x14ec798000000000000000000]
private def quoData : Array Nat := #[0x286034a04e3023104d9012d023b03f304330467022304fa042703340327037a0484022605a0031c0535044804f5056302c003230516037b0085056606ce025405240423,0x2ac0155024c03b7046d026a016700d302fa045a0195030c02dd0403038f048c0247035d0248020300a703390332023801ec037803ed03d704d1038602e9013e01e00339,0x1650202012700f6020e0153030e021101f9014102c502c90165027800ec013b02ba01a600e2030300f0034b024a0206012f013602850217018401be00f101c101c402bd,0x100000000,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 4 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 4 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 4 (row i)) nn res quo word words_read
    (fun i => raw_fit 4 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M4R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M4R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0x3ce5847ac70000000000000000000000000,0x14ded9800100000000000000000000000000000000000,0x47bc94978c000000000000000000000000000000000000000000000,0x3ce58478a70000000000000000000000000000000000000000000000000000000,0x9628af26c700000000000000000000000000000000000000000000000000000000000000000,0x9628af2401000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 4 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 4 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 4 (row i)) nn res quo word words_read
    (fun i => raw_fit 4 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M4R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M4R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0x9c33ab966b4b898c0b3482fcb4429a331a2adc8d7fe7eeac40f86c72470857746cce0104d4289ba64f69a,0xac2fc56cc84ca1e6331a08cf1312f61ea2ae8e223326df9b0f0827713f75aaa6fc834b77c56c07a737403,0x5a094c47d5cee5ea376790f6ec66c9e6e3c82fa74d7cbd0b40ee424ed5825494e025693da5f7ea223fecc,0xc0053e3e0d8bcc12ea97b0ebf1c7d9555bb1f6b4f75b469085787ab87aefc37b87ea99e92ea2346071cdc,0x35c0000000fbc0000000000000034f00000000000000000000000000000000000002b90000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b4a992b30e693d9554bec56c54974a20b1b2ca36b6194]
private def quoData : Array Nat := #[0x81019d016700e5012d010002490134017400b502590225019901ce00f80102025000be0079028300d102db025701e100ae019f02270175002e01980130015b022e0217,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x15400d8012501c6029100f80013009e0175028f009101b301c802010201028001c601d7014800cc0092024b01fb015d009f01a602c802640260023201a9001c00dd018d,0x48002b0014000e00940003006c002500150051004c002500250075002b0055008a003d008c0062001e00530051000500260031008a0007001b0050008100090062007a,0x0,0x10000000000000000000000000000000000000000000100000000000000000000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 4 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 4 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 4 (row i)) nn res quo word words_read
    (fun i => raw_fit 4 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M4R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M4R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0xd700000003ef00000000000000000000000000000000000000000000000000002b9000000013a00000,0xfa60e5e5a21464f0c022cfb854dd60bff794838f90fb6a0a624f86695069920a7515942e6589b0753dcbd,0x1992ff25aa962d5227ddeb0898c837647d7ebc0e0b710d604caa76e16391f3df7968040207c68deffb787,0xd79e4ccba0c16da96235c65615d77c5e7c06890e48c1397104aeb3dae453ea755b54ab575ea9cf378311e,0x35c0000000fbc0000000000fd0000000000000000000000000001db000000000000000000000000000000,0x2c7d945ddc69e82de7e94d6615402126179e43665d0a2c8c295514d51516960b21d2ec6041d2c581b9b3f]
private def quoData : Array Nat := #[0x0,0x26f02c0028501ef0298032d02dd027c045a026704ce0526022d033802d503b202a0036d021b0410033502d8030604b403b5012304a1039d0392049502ba0162010e0316,0x8001bb010601d800d3014b01c70235017b01bc00010150011e025d003400ca00d9002e01bc02250086003b0084014e00ee02370088009700ae003a01ff0142011501d6,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x3bd010402250285049801a6040e023902e2034f0120028700fe0344016c020500d702e1032e01e900e3019b018f010f02c602170039024804710155020c041e029c03d4]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 4 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 4 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 4 (row i)) nn res quo word words_read
    (fun i => raw_fit 4 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M4R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M4Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0xc1800035e00001300003550000de80001100000d580003cc00006e00002270000ac80002e10000f500002d900006e40002a7000015c0002c90000d4400028d0000b38000211000062c00017e0000a44000165000036800009e0000fa80003000000a1000029d00001e000024e,0x9cc00031e0000eb800038f0000f5c0002e80000c300002740000f340002070000b9800033a0000094000174000002c00009400004a00003df0000dd80002b20000e7800007300007e80002790000fa800002b0000ee400025b0000208000333000031800033500005b0000237,0xac400038100003bc0001650000e28000124000056c00013400005d80003e90000b3800006100002e00002c10000f200001990000900000146000087c0003cb0000c240002d4000031c0000970000ab00001e0000010000005f0000afc0000070000dac0000b90000c38000364,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e840000de0000824000332,0x28a00007b40003c900004940000000000000000000,0x14c0002c70000980000000000000000000000000000000000000000000000,0x3cc00025800004780002c700000000000000000000000000000000000000000000000000000000000000000,0x14c0001ed00009800000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4780003c9000049400038c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x3cc00025800004780000a700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x96000028a0000f240002c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x96000028a0000f24000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x9c000033a0000b9400026b00004b80000980000c08000334000082c0003cb000044000029a00003300001a20000adc00008d00007fc00027e0000eac0000400000f840002c7000024400030800005740003460000ccc000201000004c00014200008980003a600004f400029a,0xac00002fc000056c0000c800004c800021e000063000031a000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0003750000aa800026f0000c8000034b000077c0000560000c040003a70000374000003,0x5a00000940000c440003d50000cec00025e0000a34000367000090c00036e0000c640002c90000e6c00023c000082c0003a700004d40003cb0000d080003400000ee40000240000ed4000182000054800014e000002400016900003d800025f00007e800022200003fc0002cc,0xc000000530000e3c00020d00008bc0000c100002e80002970000b0c0002bf00001c40003d900005540001bb00001f40002b40000f740001b4000069000008500007840003ab00008780002ef0000c340003b800007e80002990000e900002ea0000234000060000071c0000dc,0x35c00000000000000000000000fbc00000000000000000000000000000000000000000034f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b900000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800029900002b000030e00006900003d900005540000be0000c540002c5000049400034a000020800031b00002c80002360000b60000194,0xd7000000000000000000000003ef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b90000000000000000000000013a0000000000000,0xfa400020e00005e40001a2000014400024f00000c00000220000cf800038500004dc0001600000bfc000379000048000038f000090c0003b60000a0800026200004f8000066000095000006900009200000a7000051400019400002e400025800009b000007500003dc0000bd,0x19800012f0000f240001aa00009600002d500002240003dd0000eb000008900008c800003700006440003d70000ebc00000e00000b40003100000d6000004c0000aa400036e00001600003910000f3c0001f70000968000004000002000007c000068c0001ef0000fb4000387,0xd780001e40000cc80003a00000c140002da00009600002350000c6400016100005d400037c00005e40003c0000068800010e000048c00001300009700001040000ae800033d0000ae40000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0x35c00000000000000000000000fbc000000000000000000000000000000fd0000000000000000000000000000000000000000000000000000000000000000000000000001db000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2c40003d9000045c0001dc000069c0002820000de40003e900004d4000261000054000002100002600001790000e4000036600005d00000a20000c8c000029000055000014d000051400011600009600000b200001d00002ec000060400001d00002c40001810000b9800033f]
def rd : Array Nat := #[0x60632d4800f9c94dec0058c4f504003000000000000000000000000000000000000000000000000000001,0xf148e6e40042d31524007a28f208003540000000000000000000000000000000000000000000000000400,0x49a18b74008ff1edf800a9825fac006840000000000000000000000000000000000000000000000100000,0x94dfdb2000dcda1ae00007b0548000bf00000000000000000000000000000000000000000000040000000,0x1c06aab40056d89b54009c6759ec002100000000000000000000000000000000000000000010000000000,0x829495b400f3ed14c4006dc4ba6000a400000000000000000000000000000000000000004000000000000,0xdba7f90000cca0d3c000ee8ba2f0000cc0000000000000000000000000000000000001000000000000000,0xaffc533800dddf83b0003c9efc18004a00000000000000000000000000000000000400000000000000000,0x679d182800587aa29400c4deebac00de00000000000000000000000000000000100000000000000000000,0x3bd77584006ff576f000819fa190008b80000000000000000000000000000040000000000000000000000,0x78748f4400df9fb64800d9e87de8003080000000000000000000000000010000000000000000000000000,0xe0c05f940096911be0009d7b8f98009dc0000000000000000000000004000000000000000000000000000,0xdc800000005140000000002f9000000000000000000000000000001000000000000000000000000000000,0xfc024754007df5d80000e254b4bc00f040000000000000000000400000000000000000000000000000000,0xbfeaa7e400509903fc00cd510358009100000000000000000100000000000000000000000000000000000,0xea8b2494003a786a5800fb60e948004980000000000000040000000000000000000000000000000000000,0xec91141000cc934ce800c3611b34005300000000000010000000000000000000000000000000000000000,0xefab1d780035a6786800c2a8820000f040000000004000000000000000000000000000000000000000000,0xf83ecc8000683dc6a800538e1748005e40000001000000000000000000000000000000000000000000000,0x351e97400028fb83f800335e63e0006200000400000000000000000000000000000000000000000000000,0x27a6a2a000f408cab0002ce2115400f4c0100000000000000000000000000000000000000000000000000,0x1430fe30010000000000000000000000000000000000000000000000000000000,0x3aea3a440100000000000000000000000000000000000000000000000000000000000000000,0x9628af2401000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x505e46dfa9c2e82a0d1a2b359cfdbae7b7924a24fb691f8c9c17c12d9d03,0xb6b15f26b4d16c8b553007d57ab7149d0ef8fd543f1120675a90d88a4824,0x22c21a62427223f43ac61dbbd16a6914cea3f1850a33c2167e5edb1982c7,0x1cdb55e2842fc27cb82358c0987aa09d7b8a8f2a2dd45bd1c477b0d80424,0x85de558fca8bc0833b5eb4e60102037d9880ce26ee31b08eb0cf82fabc6,0x6eb08f06b73f7e01942ed30abb1431324aee5ce6757ed1857475300ddba4,0x47d8b42d4d3e9a9b670a8d1c33dff16ae42c250171223375e8e77fc67a1,0xd3001f3326b8e08b26335af9996adfd0fb23ba11f2d8b5a9c2830709085f,0xb45acbaa0288d71e99f1149f459b0be50d65b0a589f01eb7816382985780,0x59552a63799be377d4c93e650523e79026e861546943ea6a1469e9843640,0xc0f301c6a567358df62082e48be356f4bd97f1b4ba4b839262debaab325c,0x6c7d2ad9b6db9e3521f734346e28caae21676a3c9c05777973e1cd46164c,0x1560000000000000000000000000000000000000000000000000000000,0xb8df4ea7ecc43211ae4e44294dce77497b553ddce3985c30bf1e228312ff,0xa4467f0570b439ae81479f510ef78e976ec88d14288218804338d2dc1f50,0x60e70b26c792dfedbdaf53985789600cb0d86d66a1c3b69db6474fb7adae,0x334c6c867698b0559e260d5967bcd512c8ce1efbe988e766a80c27bb29a5,0x9e3b692327478014c00f7d560c1e6b573abb7c7c6c784568e4600d1c1394,0xc9dac77d8a469b3eed9d60a3cdc154b94a7906126e625e41d190c5590248,0xf787b48ef47ddbf93b83a73ec3eab822be9165c6f07bd21e5e4260b1d9d6,0x7c55e03b5c1e83982d5ad27615bb8eb67f0331f3a9d7905f321f9b6da65e,0xd800000000000000000000000,0x3300000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M4Norm

namespace RectangularH3.BandCoordinate1522.M4Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M4Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0x10df124914741041123812d110751412104f0dc40c920e350bfb12be0d9e0eba0995143915c20d25101b0f740bb60ee412bf0e710f6a0e3106d60d630c33103b0c030ce8,0x120015ee1466115e1216122a0fa11357125410de0cd00fac0c0b143210360ee30c13104414d00c8b114e12f10c6c0c7214ea0ea80dfd111f08a70f290fde115d0ed80f48,0xd540ec10f9c106a0f810e3d0fee10ee0f8b0e8b0c910e150cd713050c530cd408a60ed211240b9c11c30e200c710bd710090b7b0a030b2108cf0f720d3d0df60a710deb,0xd7810990fd50c0b0f7d0b9a0c8e10330d570c870a0b0bb9087c0f870c9f0b610a380bfb0e460a380d7c10cc07c10ad510590e860c4b0ac5073f09e90bac0bc20c110bdd,0x10ca0fde0eb30f3712b00ec80fde0e800f920fd80ca50df40aee11da08e00ce40b270faf0fcb0d600faa0f1a0b0d0ad811b50ca10b610c660c1010cd0af40b950a800bc9,0x11ed1307119a116615c112300e8c143a124b116d0df6120d0bf313850f2a0e100b3c0f81150f0d32121615340d190f85161f0eb20d8d0e720ddd0dac0f2910320db90eb9]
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
    M4R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M4Norm.T0

namespace RectangularH3.BandCoordinate1522.M4Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M4Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0x13ab140312df131517aa11da126614bb140a12540e9211a90f5617df0ece10750d79120214240f0613f315010d960cf1169110090da30ef50d79138311010fc40e911054,0x1239157517c313ac125a146d14ab180b138a10b90d9c116f0e6c16be10f511e50d30138e18200cf3132e124b0ed00e5d15dc10d10ee310b308f6103d0f5311f60f78108d,0x11a015bc1363125511200ece119c13f510880f030d020f780d9a124f0d950eb50acb110414730c2911bb124b0cb50d1c135c10240e2b0f8c0a3f11b70e1310c40cbc0ee3,0x10f3139212f4110112091058102f148e1171118a0d5c0ed60d6613d310530e2f0b5e10d5149c0c301255119d0b550c361321108f0d750d1b09bb0d950f8e0fc00de11024,0x14381ad4176713c217d8144415f01a3a138f146a0fd5126f0f40167c137012cf0f8414a318f1104d14e6166e0dab0f7217ae11a10e0613460ce810f812241289111c13de,0x116e130912a510ae12fb10e2103913ed10bb10190c3111300f6715a90f4a11c20b0710b914c70d740f73106e0db80ab013340e4c0bdc0da709e80e15100f0ef20b9f0da6]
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
    M4R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M4Norm.T6

namespace RectangularH3.BandCoordinate1522.M4Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M4Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x480000000000000155000000000000000000550000000000000000000000000000000000000000000000a1000000000000000000000000000000000000000000000000,0x124113ad1238117414d014cd147317ac114712090dbb0f850dd317ff133710cd0a7512b218cf0d3f11e9127c0c2a0ec314b010f00f130dfe0b510d37105c11a80e300fc8,0x164018f5157514bd143a14b515191837134f12ce0ea1142f0e00154f105811bf0e21135917ac0f82133d14220d600f0217c6133411e712f40c6d10ce100914dd0ec10f77,0xe7d102e0f640f5b11ac0fe50fa4122c0f870d760ba50d8e0b8311b50c440d640a520fa111d50b880e5e10380a6d0a7c122c0dcf0c260d4f08840e1f0c1d0e160c680c68,0xdbe0ec60d950dba0ec00f0d0d050dee0e700e030c140c0509e313280c5d0ca007fc0f1911e20bd50dcb0c71093b0974105a0b4b0b950c0008950d810c430d5d0aa90b4c,0x10d112f511e2113516130fce1230177d112210af0d3910e40bf7117c0f400d8a0a3510f815de0bd211c814110bed1072144d0ec40e730c950ae70ccc0dde106d0cd80ee6]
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
    M4R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M4Norm.T12

namespace RectangularH3.BandCoordinate1522.M4Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M4Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0x100314a0127510c610640ec00fe213e20f380e080c41100c0cce12110e2710b70b590feb13740cc60f5c11e10c420d25137810050d93102c0a240ec40d290fe70cb50db9,0xe641169117d10e2120910d814dc16b40fe510e70cbf0d8b0d9f14dc105e11740c7a11d8157b0bcb1224121e0d0a0ed012060e5009ff0ed60b0b0fe90d750de70e421085,0x1040125c14d3117914930ef11363174810b810d30da20f6d0be311f30e9e0ed80bb3136c15ad0c5d130b11040b49101512b30dc90ca30ea20b5b10c60ca60f3a0d40102a,0xd0020100f4008f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1e5020d030f023f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M4R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M4Norm.T18

namespace RectangularH3.BandCoordinate1522.M4Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 4 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M4R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M4R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M4R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M4R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M4R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M4R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M4R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M4R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M4Norm


namespace RectangularH3.BandCoordinate1522.M4Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inl 4)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inl 4) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inl 4) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inl 4) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inl 4) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M4Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M4Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark4_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 4) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 4 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark4_arm_containment1552
end RectangularH3.BandCoordinate1522
