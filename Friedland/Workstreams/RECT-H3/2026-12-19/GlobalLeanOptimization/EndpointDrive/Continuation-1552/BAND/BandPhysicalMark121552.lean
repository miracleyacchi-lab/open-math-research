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
namespace M12R0
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def resData : Array Nat := #[0xc0ae12af6204484b7eab84ece3529be6976f9ddd4223c12087c4f07498c6a47b9e5d1b06d7adab0e28d15,0x90bc46f21b78ef45fa563e54472c6d7fb0d98daa84196b0a0997c63b0b60762afda6607cd201e3af3241d,0xef99fc0673215468fb0426d45c9273eb5b53e735017625d247057ac0b76074c848adac9dec938491209fb,0xdef4b5a252c51431f10d10f32b7d9e9ec18a632adc466b0a197b4acd01cd1a5b104f1248abe859de7917,0x349e0a1bbec0000000,0xc38655b400000000000000000]
private def quoData : Array Nat := #[0x3ce025f026601b104420085040b038602e702a702de0389040a042403bf03d2041702d0052d040e041f052b046303d2040a036b0441028300a20456056002df046d0467,0x151030a0351030e02c2039b0332035003c304160235042e01ef058c01f20374021e0212038f04fd01d300c7023503ca03a003b402ec026402b6027f04a1027f01fc0432,0x1a9027700ff01ac01b101c502ba01ff02d40120037c034c01f20192013d019f02b701de00a302b20198035c025702c200e400dd03730288023602c900d500b3013c0229,0x100000001,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 12 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 12 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 12 (row i)) nn res quo word words_read
    (fun i => raw_fit 12 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M12R0
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M12R6
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def resData : Array Nat := #[0x64a50cc650000000000000000000000000,0xc3b825b40100000000000000000000000000000000000,0xce1bbec6e000000000000000000000000000000000000000000000,0x64a50ce5a0000000000000000000000000000000000000000000000000000000,0x2974986c6500000000000000000000000000000000000000000000000000000000000000000,0x2974986c01000000000000000000000000000000000000000000000000000000000000000000000000000]
private def quoData : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 12 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 12 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 12 (row i)) nn res quo word words_read
    (fun i => raw_fit 12 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M12R6
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M12R12
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def resData : Array Nat := #[0xc15a7e588b1b5801db7dc7f233bd096e793291a4eb6c41817c5b4476fc80450526457cdc80ba2b34b136a,0xac2fc56cc84ca1e6312608cf1312f61ea2ae8e223326df9b0f0827713f18aaa30c834b77c56c07a737403,0x4fb75b8746042ccc634b4b1ace3cd2895ce6679ad8df7b8c7bd2192193827cd461fb709f892d13602498e,0x4f086c5bbd775a50b6daa0d1c4c36992c9c9ee2e37f155a85108d14b362cb5aae80595e376083e2038044,0x36c00000007ec0000000000000016200000000000000000000000000000000000003db0000000000,0x82bbb7b6d96a4e94fda16bc297fd4280cad0b255b49062b30e693d9554bec56c54974a6931b2ca3655994]
private def quoData : Array Nat := #[0x15d012301aa01d9012500720164012101af00af015d013d02550111016001320121005a016000b20199029501c5024a019201b20125016c001801b102140182026400b0,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x14a01a7027701b20398014800180195025803d000b5031e022b026a024b02f002d902350281018901d4028202fc027e00ad01ea04020308024a035e0328004801ba029e,0x104009a004a00330213000b01830086004d012401100087008501a40097013201f100db01f6015f006d012c01230014008a00b201ef001b0063012001cc0020016001b5,0x0,0x10000000000000000000000000000000000000000000100000000000000010000]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 12 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 12 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 12 (row i)) nn res quo word words_read
    (fun i => raw_fit 12 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M12R12
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M12R18
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def resData : Array Nat := #[0xdb00000001fb00000000000000000000000000000000000000000000000000003db00000003a900000,0x3d7ac7cc87f25ae6001bf659aa67594efe555bd0385e8ae792a6ae8698a4f1aa5d85b0e5d1e6e7657868,0x5377dc9e4ec0ae5bb104dd2a372acc4678e7ec0772764537235533b01ed1d82a71a5155dce54694e970d6,0xd79e4ccba0c16da96235c6561ed77cdf7c06890e48c1397104aeb3d97053ea755b54ab575ea9cf378311e,0x36c00000007ec00000000033d00000000000000000000000000017e000000000000000000000000000000,0x3905a0ea78c4adcc74e44477c0dc074bfde3efc0ec2ee30d8f968932bd1e1acaa7c657213e802eb771311]
private def quoData : Array Nat := #[0x0,0x23d01da028100e801fa0220028002a5034501eb03450470024b037a0367037d01d8031402850423038902a403140452048e01f8031602ed01c503bd031f0288017e034c,0x75019500f001b000c1012f01a00206015b0196000101330106022a003000b900c6002a019701f6007b00360079013200da0207007d008a009f003501d4012700fe01af,0x0,0x0,0x1d4007801ca01f6028801500259009001f0020c00b9019d00c901800121016e002e018001b3011d0074005d013d008c012101e40025012102940128017b024702140271]
def res (i : Fin 6) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin 6) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt 12 (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin 6) (k : Fin 34) :
    (∑ w : Fin 51, (wt 12 (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt 12 (row i)) nn res quo word words_read
    (fun i => raw_fit 12 (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M12R18
end RectangularH3.BandCoordinate1522

namespace RectangularH3.BandCoordinate1522.M12Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def ad : Array Nat := #[0xc080002e100002ac00036200000440000840000b7c0002ab000084c0002ce000035000029b0000e680001760000f9c0001dd000042000023c00001200000870000c4c00030700004980000c60000a440003b90000e5c00011b000006c00017a0000da800030e000028c000115,0x9080003c400006f000021b000078c0002f400005f800025600003e4000144000072c00006d00007f800030d000098c0001aa00008400001960000b08000209000097c0000630000b0800036000007600002af0000da400026000007cc00012000001e00003af000032400001d,0xef800019f0000c04000273000021400014600008f8000304000026c0001450000c900002730000eb40001b500003e4000335000001400036200005d000024700000540003ac00000b4000360000074c00008400008ac0001ac00009dc0002c9000038400009100002080001fb,0xdc0002f40000b5800022500002c4000114000031c0003100000d100000f300002b40003d90000e9c0002c100008a40002320000adc00004600006b00000a1000097800034a0000cd000001c0000d1800025b00001040000f100002480000ab0000e8400019d0000e78000117,0x3490000e0800021b0000bec0000000000000000000,0xc3800006500005b4000000000000000000000000000000000000000000000,0x640000a500000cc00006500000000000000000000000000000000000000000000000000000000000000000,0xc3800038200005b40000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xcc00021b0000bec00006e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x640000a500000cc00025a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x294000349000086c0000650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x294000349000086c000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc140001a70000e5800008b00001b400018000001d800037d0000c7c00032300003bc00010900006e400039300002900001a40000eb40002c4000018000017c00005b400004700006fc0000800000450000052000064400017c0000dc800000b0000a280003340000b1000036a,0xac00002fc000056c0000c800004c800021e0000630000126000008c0000f100003100002f600001e800022a0000e8c000222000033000026d0000f9800030f0000080000277000013c0003180000aa80002300000c8000034b000077c0000560000c040003a70000374000003,0x4f80003750000b8400034600000400002cc0000c6000034b00004b00001ac0000e3c0000d200008940001ce000066400039a0000d8c0001f70000b8c00007b0000d20000192000019000038200007cc00014600001f800037000009f80000920000d10000360000024800018e,0x4f00000860000c580003bd00007740001a500000b40002da0000a0c00011c00004c0000369000092c00009c00009ec00022e000037c00031500005a8000051000008c0001140000b3400022c0000b580002ae00008040001950000e34000360000083c0002200000380000044,0x36c000000000000000000000007ec000000000000000000000000000000000000000000162000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003db00000000000000000000000000,0x8280003bb00007b40002d900006a40000e900004fc0001a100006bc00002900007fc000142000080c0000ad00000b00002550000b4800010600002b000030e00006900003d900005540000be0000c540002c5000049400034a000069000031b00002c80002360000558000194,0xdb000000000000000000000001fb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003db000000000000000000000003a90000000000000,0x3c00017a0000c7c0000c800007f000025a0000e600000010000bf40002590000aa4000275000094c0002fe00005540001bd000003800005e00008ac00027900002a40002ae000086800018a00004f00001aa00005d800005b00000e40001d10000e6c0002760000578000068,0x53400037d0000c9c00024e0000c080002e50000bb00001040000dd00002a300007280002cc000046400038e00007ec00000700007240003640000534000323000055000033b000001c0002d10000d800002a700001a400011500005dc0000e5000046800014e00009700000d6,0xd780001e40000cc80003a00000c140002da00009600002350000c640001610000ed400037c0000df40003c0000068800010e000048c00001300009700001040000ae800033d00009700000530000ea40003550000b540000ab00005740001ea00009cc000337000083000011e,0x36c000000000000000000000007ec0000000000000000000000000000033d00000000000000000000000000000000000000000000000000000000000000000000000000017e000000000000000000000000000000000000000000000000000000000000000000000000000000,0x39000005a00000e80002780000c480002dc0000c740000e4000044400037c00000dc00000700004bc0003de00003ec0003c00000ec00002ee000030c00018f000096800009300002bc00011e00001ac0000aa00007c400025700002100003e8000002c0002b70000710000311]
def rd : Array Nat := #[0xa4e01b80002c0328680007e40bdc003400000000000000000000000000000000000000000000000000001,0xbba3c8300067e9a7a0003178a29400e900000000000000000000000000000000000000000000000000400,0x313cdca00039b6dc980092093794005440000000000000000000000000000000000000000000000100000,0xa1fc5f24005e01349c007efe961c00ab00000000000000000000000000000000000000000000040000000,0x662e515400bde90c9000b5513488000480000000000000000000000000000000000000000010000000000,0x9285443c00d54afa98003ba985d800bb40000000000000000000000000000000000000004000000000000,0x89c3ee9400572da1c80003ca154c004440000000000000000000000000000000000001000000000000000,0x2d025f4000085c2f8000c44dc694002080000000000000000000000000000000000400000000000000000,0x1d0e51f800d351688800297da1d000d300000000000000000000000000000000100000000000000000000,0xf7acd00c00255f9cf400912ecc14009340000000000000000000000000000040000000000000000000000,0x8927c970005a3ef29c0023c41c2c00e5c0000000000000000000000000010000000000000000000000000,0x4f00aaa0000143f394004b588ec800e440000000000000000000000004000000000000000000000000000,0x20800000007140000000002a9000000000000000000000000000001000000000000000000000000000000,0x278c33e4002ec299e80073f34f44006380000000000000000000400000000000000000000000000000000,0x8deee2400b6f1ccdc00394af728007ac0000000000000000100000000000000000000000000000000000,0x57d2e60000f5997488008f932ad800bec0000000000000040000000000000000000000000000000000000,0x4f1b8b8004571f7b400d4336760003380000000000010000000000000000000000000000000000000000,0x53764264009b0a587000cc1bacc0009280000000004000000000000000000000000000000000000000000,0x567876d400fa5005b400afcb408400aa40000001000000000000000000000000000000000000000000000,0x2cf62a40064704ecc00cc49ef5800f040000400000000000000000000000000000000000000000000000,0x75a1e7cc0058d688f40079072c7c00cd80100000000000000000000000000000000000000000000000000,0xd221f88010000000000000000000000000000000000000000000000000000000,0xa05525640100000000000000000000000000000000000000000000000000000000000000000,0x2974986c01000000000000000000000000000000000000000000000000000000000000000000000000000]
def ud : Array Nat := #[0x27038cc5f21c1cf2eb16a49964a5a93a4455f6db3ca4a0feb112bce1aea9,0xe5821acce8706402081ecea086d330e9eaacdccb48145a708b13bc1ede25,0xa1b83a0e1efa5bcb636de9c98ecf2caa6a83dfb09941f855f02eb278b4fd,0x59c6ea9d198d53934b924b6ec1d90b4d6a40d49cb10861abe13145b8d1dd,0xb1cfb2b43fd5dea71b9dfbcbae510bb1c47ed166b34c46c6fcb0623bcd2a,0x1113870e764c372ae04c101c9b7f1bd4065fb02e89f637491fb2d4f7b6d5,0x2cd68743d2be207735b0f42b7d3629debd9bbc7947c52ce12f7b0138c8b5,0x46fa5adeb1e0a4090ad194be1eb2b505d2a8151e63e4acab53b8dd9bf078,0xf86c03c821c85ef75c43f45ee755d61fd79d3503556d34709ad9f47137a4,0x1df988a8c6f49c59881d14e338c24eaea06c467034f5764a6b615dcc73ad,0x872839f10e81e8a4ea9427c63e4d3438cc5a0f10d07a5816ce87e6e78c9a,0x44cac3a57d45c3c06228d1ed6820ae152d85ae047b7dd7d27a0f53323278,0x17f0000000000000000000000000000000000000000000000000000000,0xac0ae9d2cb3c374f5fca8a089df55214aea0d339398196efccedc82a750c,0x570b854e18b91f664e922f2c86e51cbf6212bc0df824a82f6d2ca600d383,0xb4d5fa87d8db0f29f9790a278805761d02d17fd4f066af91813317e93172,0x6f366e9497be6701f6ad3d55b7cc959af60d962c4be7387defdb750bc5b3,0x548a2f5fc4d55085a853d7737516c8064c75fadf931f7c723c413dd356d4,0x68a3de7c355289f044f2d95d3ee1190873b0705fd60a615d3257a2f70e53,0x9726f2ac613c0d38d4a2b11fe43f494f49e9f6755fc3a10b6f5bf4780fac,0x2d41b7d75bafe03de6a43d5a6c78552d778e4a1d71cceeacf7e505bd373c,0xde80000000000000000000000,0xa0000000000000000000000000,0x4000000000000000000000000000]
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
end RectangularH3.BandCoordinate1522.M12Norm

namespace RectangularH3.BandCoordinate1522.M12Norm.T0
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M12Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨0+i.val, by omega⟩
private def qd : Array Nat := #[0xd590cbd0edb0e4f07a70b2a0c780cee0ad909fc0b4f0de90e010ee10c600b43087a0ce608c6083108490dd106e80a750d640b560b3d0cc90ca60e3a0d2d0e5006fb071a,0x10ed12cf134e11d30bee1302104b11250da10f210dd310021140138d0e1710ff0e5011910cf70bc80c070e2c0b180ef2111b0e23114e10440e9b0e7d0e3615e309cd0a95,0x117513d4160611740fac136412970fed1000114b0e87121d1169171210e811230eed12d30ef60f9d0a44133d0be60f22137d101410fc11e9107d13891179162b0b9f0a06,0x9280cef0cf20c2f08300d7e0e2b0a7a0a21097a0a1f09950b780e1709730a1c0b580a9c09d3070d09e10a4d07ab08ca0b240a9e09820ce10af00d580dca0ebf06b705bc,0xc60115d11940f0a0b190e8f0e570d900c800c8e0ac811450f1e11dc0e930fc70d560fcc0ddc0bde09230ecf0ba70d26102f0e0b0e8d113c0e1c123f109213670993072a,0xe3e153011290df008d60dc40c5f0e550d800cab0b23106f0e9c10080c8c0c480e3f0dcf0b900b950b6710b0094c0b1211340e340c8c10370b7009040f8b14130a89081f]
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
    M12R0.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M12Norm.T0

namespace RectangularH3.BandCoordinate1522.M12Norm.T6
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M12Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨6+i.val, by omega⟩
private def qd : Array Nat := #[0xcbe14d8149c0fed0ced136f10420e850fa20db60cd412080e3712340e480d450d9f0ef20e150ca20a850fdb0af10e2013e30fdc0d4b0ffe0e250cbe10f014900afc06ee,0xffd158a163512540e7c13dd126d11a511061125106d1350122f16a3100d115610b410a611320ee40d5e14640cc210c0160611350fbd14d511e510aa155f18300cd60973,0xe1c0fdc112f12560ba30f6b0ffe10ad0efb10ef0c2612d212da11ab0ef512900e6810900bc40b010bf712ae0bb70c7c10f90ec10ea90f8d0c480fde118814220b060a95,0xf35144211480ee60ad60f730fae0e640d800f780d550fd4109711d90ef10e210c010c1c0c530be00c2f11ef0a990c4d10660ef20eca0fbc0c360b5f11d2144f094307d5,0xbf00dfc0d9e0b7c0a650d470cb20aa30a120ba609d80dea0c5d11380cae0c010b870cfb0c0f0aa908180ea908290a760e230b270c1a0edc0afa0d340d70108b088a068b,0x8f30a6a0b3d0be906d90b9b0c1a0a7e0891093a084f0b390a320b800bb00a5308d30c4e08fc0663074c0a7405f80a450c190a0109c60b000abd0b380c9e0c40053204db]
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
    M12R6.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M12Norm.T6

namespace RectangularH3.BandCoordinate1522.M12Norm.T12
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M12Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨12+i.val, by omega⟩
private def qd : Array Nat := #[0x5300000000000000c00000000000000000013a000000000000000000000000000000000000000000000091000000000000000000000000000000000000000000000000,0xd0a131810db10870d3a12510ffe0e4e0e820bc40ae10ff60f2b14d40fcc0e780f050db20cd00d4d0bbd11110b600b9c135a10690da714530e89120b1092157f0c30082b,0xbda10a90f3d0d7c081f0d86101e0ba60b320bbb0b390cad0d7a0e300af30c480c390eec0aae09cb09c10f20067e0aef0e510bea0b5c0ed00b450dbe0fe31008075c0746,0xd0e11ea10c40f8a0cf9101211370c4e0e240e7c0da50dab0ea7156c0eb20e2a0ff110740da30db90c24112b08c80d6712860e9b0dd00ecc0b6e0dcc0ea212d30a6f08cc,0xdf2118f11800f2e0c28115010d60e200ce70e280d2a1142111c133e0e1c0e2e0aec0b950d080a850b2c11840b120bd510ba0de30e1d0e5e0b050e9d0fea12a809e50748,0x112d12c9161f14900d0511ed127312301250106e117a141c144c160d110710f80f23134e0e6c0d980d2514880b5a0fd015fb11521048104210d00fdf13f715100bf80ac1]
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
    M12R12.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M12Norm.T12

namespace RectangularH3.BandCoordinate1522.M12Norm.T18
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M12Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨18+i.val, by omega⟩
private def qd : Array Nat := #[0xe090d7b0e9b0f700ad20f930e090e300b4e0c380b6a0f110ec70f470ddf0d910be60f310d9a091a09b30e7809af0bea0f130da60e510cdb0c240c480f37119e08120693,0xefe0fd60f9c101409160c4b0ccf10290c520ec70af60e32103810280dd50fc10df1100009b609e20b0f0eaa098f0ba20e0b0cb10d8b10280f2f0eaa0fe1118408e00a04,0xd0115ba114e10e80bd81218121a0e600f540c510cbb12e0109f13a410cd0dc80e410da00e040d9b0d1f12e80b680cea15ac126d0efb100b0a9c0dda110a14eb0b5906a7,0x160091002c02130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x100080005000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0]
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
    M12R18.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M12Norm.T18

namespace RectangularH3.BandCoordinate1522.M12Norm
open RectangularH3.BandCoordinate1522
open scoped BigOperators
set_option maxHeartbeats 5500000

theorem exact_all (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, (wt 12 i w : ZMod 1009) * (RectangularH3.BandCoordinate1458.nn w k : ZMod 1009))
    = (am i k : ZMod 1009) := by
  by_cases h0 : i.val < 6
  · let q : Fin 6 := ⟨i.val, h0⟩
    have he : T0.row q = i := by apply Fin.ext; change 0+i.val=i.val; omega
    have ee : M12R0.row q = T0.row q := rfl
    simpa only [T0.arm_part, ee, he] using M12R0.exact_arm q k
  by_cases h6 : i.val < 12
  · let q : Fin 6 := ⟨i.val-6, by omega⟩
    have he : T6.row q = i := by apply Fin.ext; change 6+(i.val-6)=i.val; omega
    have ee : M12R6.row q = T6.row q := rfl
    simpa only [T6.arm_part, ee, he] using M12R6.exact_arm q k
  by_cases h12 : i.val < 18
  · let q : Fin 6 := ⟨i.val-12, by omega⟩
    have he : T12.row q = i := by apply Fin.ext; change 12+(i.val-12)=i.val; omega
    have ee : M12R12.row q = T12.row q := rfl
    simpa only [T12.arm_part, ee, he] using M12R12.exact_arm q k
  · let q : Fin 6 := ⟨i.val-18, by omega⟩
    have he : T18.row q = i := by apply Fin.ext; change 18+(i.val-18)=i.val; omega
    have ee : M12R18.row q = T18.row q := rfl
    simpa only [T18.arm_part, ee, he] using M12R18.exact_arm q k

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
end RectangularH3.BandCoordinate1522.M12Norm


namespace RectangularH3.BandCoordinate1522.M12Norm
open RectangularH3.BandCoordinate.Mixed1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def actualMat : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i k => am i k
def leftMat : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i k => u i k
abbrev hMark := H (.inr 7)

private theorem free_nat : ∀ (i j : Fin 10), Hnat (.inr 7) (ce (.inr i)) j =
    if i = j then 1 else 0 := by decide +kernel
private theorem pivot_nat : ∀ (i j : Fin 24), res i (ce (.inl j)) =
    if i = j then 1 else 0 := by decide +kernel
private theorem free_rhs_nat : ∀ (i : Fin 24) (j : Fin 10), res i (ce (.inr j)) =
    (1009-Hnat (.inr 7) (ce (.inl i)) j) % 1009 := by decide +kernel

private theorem negCast (n : ℕ) (hn : n ≤ 1009) :
    (((1009-n) % 1009 : ℕ) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn, show ((1009 : ℕ) : ZMod 1009) = 0 by decide, zero_sub]

theorem typed_free1522 : hMark.submatrix (fun f => ce (.inr f)) id = 1 := by
  ext i j
  change (Hnat (.inr 7) (ce (.inr i)) j : ZMod 1009) = _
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
      change (res i (ce (.inr q)) : ZMod 1009) = -(Hnat (.inr 7) (ce (.inl i)) q : ZMod 1009)
      rw [free_rhs_nat]
      exact negCast _ (Nat.le_of_lt (Nat.mod_lt _ (by decide)))

#print axioms typed_free1522
#print axioms typed_normalized1522
end RectangularH3.BandCoordinate1522.M12Norm


namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 M12Norm
open Matrix
open scoped BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

theorem actual_mark12_arm_containment1552 (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (.inr 12) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 34, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using sparse_selected_zero1522 12 z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce typed_free1522 typed_normalized1522 z hk).symm⟩

#print axioms actual_mark12_arm_containment1552
end RectangularH3.BandCoordinate1522
