import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW37Read801858AWords : Array Nat := #[0x12bba5b28824a96a8ec2264d2512, 0x2532e931befef1535a28c388ed3e, 0x1f83128b57b58d751a36bdd5fa29, 0x3f0476a119efdb461858cb365f04, 0x11153f3b211235762633e6324c42, 0xc804925174b9f67cf0129431477, 0x895c3d6859145126ebd0eefac24, 0x1a0289a6dd99f4e156ea7db20917, 0x2e66850290c78602e3c25de87119, 0x30fb6a71766c1987115743c2d350, 0x6e5ed23772cea3f4c4d725b70f4, 0x24d1970c78b82517911b985007af, 0x571918bcf0d8eeceb96410951a2, 0x38d03f1bec3de5209613f3d4c91d, 0x1ef1d2a7dee08d02e191e9f23a2c, 0x20b78b83438677fa2b11d3b77668, 0x1cfa92df40d92744650fdf76d22f, 0x13f3f5c7dfdfc3f42796d83590df, 0x42731c388064ce0848a058c358, 0x101d82cb1d4c1f01ac0d36efbe1a, 0x30728edd060d9a1dd4f45d0d29b5, 0x3286db5a498d8d344ff781d7e5f7, 0x1622b21afc26fd5bea8bb63c2827, 0x3053e9bf1c2d7dd572286218a79a, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW37Read801858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW37Read801858AWords i.val j.val
def BandW37Read801858BWords : Array Nat := #[0xf70000168000040, 0x1e40000044000305, 0x500000f7c00021a, 0x22a0000f18000004, 0x6a00009640000dd, 0x2520000e38000202, 0x1af00004600000b6, 0x277000044800021c, 0x1, 0x4000000, 0x10000000000000]
def BandW37Read801858B (i : Fin 11) (j : Fin 3) : Nat := bandRead26_1858 BandW37Read801858BWords i.val j.val
def BandW37Read801858RWords : Array Nat := #[0x3ed2e8ff, 0xa4ac47f, 0xf519a9d, 0x1127385a, 0x81eb26d, 0x34ab14a0, 0x3c44e5a5, 0x2f08c63c, 0x74f42d7, 0x125b0a2, 0x5de431e, 0x1979caa8, 0x21394dde, 0x288aa96a, 0x23ce22d4, 0x1db4104d, 0x3c7a2714, 0xb6f1c72, 0x28d020ef, 0x37f00f6e, 0x26b6bb6b, 0x39e0685b, 0x2d228f79, 0x325eb700, 0xf716840, 0x1e404705, 0x50f7e1a, 0x22af1804, 0x6a964dd, 0x252e3a02, 0x1af460b6, 0x27744a1c, 0x1, 0x400, 0x100000]
def BandW37Read801858R (i : Fin 35) (j : Fin 3) : Nat := bandRead10_1858 BandW37Read801858RWords i.val j.val
def BandW37Read801858QWords : Array Nat := #[0x7a60a42072e, 0x5d5052a051d, 0x66609d106a2, 0x5ba07090470, 0x2cf061d0361, 0x3e508a3051d, 0x65f07460602, 0x68a0aae0596, 0x5e608b00562, 0x5f907150440, 0x6bb09ee0775, 0x50f06fc041e, 0x77c078405ea, 0x60c072c062b, 0x7840b1c067c, 0x3f70535045e, 0x40e04f90454, 0x5ed065204b4, 0x42105f10481, 0x5c6088807a2, 0x65609450580, 0x69d07bb043b, 0x8d60c900941, 0x61b07ef05d8, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW37Read801858Q (i : Fin 35) (j : Fin 3) : Nat := bandRead16_1858 BandW37Read801858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW37Read801858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW37Read801858B i)) = BandW37Read801858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW37Read801858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW37Read801858A i t * BandW37Read801858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW37Read801858R i)) + 1009 * pack 67108864 (List.ofFn (BandW37Read801858Q i)) := by
  decide +kernel

theorem BandW37Read801858Exact (i : Fin 35) (j : Fin 3) :
    (∑ t : Fin 11, (BandW37Read801858A i t : ZMod 1009) * (BandW37Read801858B t j : ZMod 1009)) = (BandW37Read801858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW37Read801858AWords BandW37Read801858BWords BandW37Read801858RWords BandW37Read801858QWords
    BandW37Read801858BWordRead BandW37Read801858Packed i j

#print axioms BandW37Read801858Exact
end RectangularH3.LowDeficit.BAND
