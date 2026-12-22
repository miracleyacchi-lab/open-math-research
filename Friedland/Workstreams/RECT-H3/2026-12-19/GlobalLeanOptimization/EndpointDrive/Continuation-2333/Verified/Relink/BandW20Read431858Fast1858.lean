import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW20Read431858AWords : Array Nat := #[0x1552b979665122acd9de13cab7aa, 0x26b3b358064533a8dd0e00dcbfa2, 0x326b4a675a77ab4ad131ea7ac69b, 0x2bce3b8704fd280806ce12d9c8e3, 0x242e6faa4c7b6f21a051096657b3, 0xfe28373a0a375e39d5a480549e5, 0x213052f3683c817347f81a1858f0, 0x2ce0cac9b1b153492b381ad008a9, 0x2a2220c31920b57ba75db08f2eba, 0x1f47e695f0a6bdb53973b08c4ada, 0x807a81c60ece76381aa2fbca93f, 0x24ee12d399acb1094cf1335cc4c2, 0x24eead6eb0e8e2d78f992e257c9, 0x2fa1eb724fa06beda51a46df2ad7, 0xe25be6d8750c375dcb820589067, 0x2c383959f68db131e412ab489e10, 0x1f5a83ab45dd2d4a8c72a82d9ce0, 0x27202c914e8a533d0cec2803fb12, 0x1a05b807964dbad536d90bcd44d8, 0x2d75cdb87c7ad6a3ac262a99eed6, 0x3f0cf9b673c0d8d3266219076087, 0x2a1de0879c15816c7b2f02d01188, 0x17423ac5e3fd06f8d0e65dd4634e, 0x1dba3eb87d2d89ba4cb96de3f429, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW20Read431858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW20Read431858AWords i.val j.val
def BandW20Read431858BWords : Array Nat := #[0x8a800026100001a4000289, 0x380001b10000ecc000071, 0x1800014f00009a80001ef, 0xe300000d200001340003ee, 0x8c40001ea000036c0000a5, 0x4fc0003bf00002b0000108, 0x6d80002a700006a800032f, 0x1, 0x4000000, 0x10000000000000, 0x40000000000000000000]
def BandW20Read431858B (i : Fin 11) (j : Fin 4) : Nat := bandRead26_1858 BandW20Read431858BWords i.val j.val
def BandW20Read431858RWords : Array Nat := #[0x7f93422d81, 0xe3f5dac467, 0x2d06a12af4, 0xb263b1ff11, 0x53b7793031, 0x28ec5c3b21, 0xa68f27d171, 0xc86d0d223a, 0x19d0e67133, 0x9292da35e0, 0x9bf6ef32ca, 0xa639f4cf78, 0x8bdf5b2112, 0xab1c2d4266, 0xa24589cae8, 0x269d7619ef, 0x120dd0b79c, 0x17931792f5, 0x88ad9930a8, 0x25e09427b8, 0xe29d5f245e, 0xe03dc091fe, 0xb82a936eeb, 0x462098800d, 0x8aa611a689, 0x39b1ecc71, 0x194f9a9ef, 0xe30d2137ee, 0x8c5ea36ca5, 0x4ffbf2b108, 0x6daa76ab2f, 0x1, 0x400, 0x100000, 0x40000000]
def BandW20Read431858R (i : Fin 35) (j : Fin 4) : Nat := bandRead10_1858 BandW20Read431858RWords i.val j.val
def BandW20Read431858QWords : Array Nat := #[0x653064204aa07e6, 0x325052003e50394, 0x6270a29070b080f, 0x5bb07230551083e, 0x6e80a4004e4085c, 0x5c406cf03d205c8, 0x79e074905b8092f, 0x368048f02dd0504, 0x63c090807b307ba, 0x61009e6070b0884, 0x6e208fe07620896, 0x5e2066e06d508b5, 0x7ee086e034408de, 0x4b8088f05dd058d, 0x49c04dc048005bb, 0x2f504e704bc0443, 0x56908d006d906b6, 0x627059603b307e4, 0x577069e04fe0641, 0x64e099d06ee0800, 0x42c059b03f003f9, 0x277029e01120310, 0x7bc087204df0a6b, 0x601076a050907d1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW20Read431858Q (i : Fin 35) (j : Fin 4) : Nat := bandRead16_1858 BandW20Read431858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW20Read431858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW20Read431858B i)) = BandW20Read431858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW20Read431858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW20Read431858A i t * BandW20Read431858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW20Read431858R i)) + 1009 * pack 67108864 (List.ofFn (BandW20Read431858Q i)) := by
  decide +kernel

theorem BandW20Read431858Exact (i : Fin 35) (j : Fin 4) :
    (∑ t : Fin 11, (BandW20Read431858A i t : ZMod 1009) * (BandW20Read431858B t j : ZMod 1009)) = (BandW20Read431858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW20Read431858AWords BandW20Read431858BWords BandW20Read431858RWords BandW20Read431858QWords
    BandW20Read431858BWordRead BandW20Read431858Packed i j

#print axioms BandW20Read431858Exact
end RectangularH3.LowDeficit.BAND
