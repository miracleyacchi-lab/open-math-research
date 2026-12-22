import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW38Read821858AWords : Array Nat := #[0x2e8021582e09988c4595faddf354, 0x760c14b6a3deb3f81b4587a97a2, 0x1882d3a070eb7e965f5fcf7f5ac2, 0x10f0aba3deb24f1e601a5358d150, 0x2d2c0964a93916a7e6d202efe6f, 0x29769eb0d8a1fa66869f4aa9cfb3, 0x217660cbbde58f3989f7f729f67e, 0x2a85350528f2b695d06703499ca7, 0x26837194d6e362f1ab73ecb14fea, 0x240a71a54b5e2ceb2d89c167d82c, 0x223a7a0fc8f5058c64ca0c1dfd48, 0x5abcb60e1fd49956a8623f8fd18, 0x1bdb9f5053d899f1c7bd0a52e39b, 0x2828499635e277b956e2c528981e, 0x2a7cca8db11126453be389beb695, 0x2001ff89bef91fbad48897dafa17, 0x1ee4cf78951cd787470dae3d411c, 0x2efc2092f830a352228c1810b97c, 0x3429d5c6d50e0a13f04bd500750b, 0x24c48ab887c6b74584019d048ed1, 0x90ea3620481121a72239e5e9ae0, 0x1a34333ea8a6a9cf9e57763de7d2, 0x16f5cf216b4ab70f1c193963bbb1, 0x3ef85dd2c283723a889c27797d67, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW38Read821858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW38Read821858AWords i.val j.val
def BandW38Read821858BWords : Array Nat := #[0x16b, 0x1f1, 0x270, 0x1b, 0x337, 0x1ee, 0x20a, 0x3d6, 0x139, 0x2cf, 0x1]
def BandW38Read821858B (i : Fin 11) (j : Fin 1) : Nat := bandRead26_1858 BandW38Read821858BWords i.val j.val
def BandW38Read821858RWords : Array Nat := #[0x14d, 0x282, 0x261, 0x52, 0x1c1, 0x1ce, 0x17, 0x397, 0x326, 0x1d5, 0x373, 0x211, 0x30b, 0x39, 0x2d4, 0xdd, 0x1b7, 0x225, 0x2b8, 0x3b4, 0x36c, 0x51, 0x370, 0x23b, 0x16b, 0x1f1, 0x270, 0x1b, 0x337, 0x1ee, 0x20a, 0x3d6, 0x139, 0x2cf, 0x1]
def BandW38Read821858R (i : Fin 35) (j : Fin 1) : Nat := bandRead10_1858 BandW38Read821858RWords i.val j.val
def BandW38Read821858QWords : Array Nat := #[0x7f7, 0xc02, 0xbfb, 0xc5b, 0x8a6, 0xcbf, 0xcf4, 0x75f, 0xa93, 0x9cc, 0xb00, 0xdd4, 0x9f5, 0x754, 0xb4b, 0xd82, 0xc8b, 0xb70, 0xbb6, 0x8c0, 0xa06, 0xeee, 0xb64, 0xab9, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW38Read821858Q (i : Fin 35) (j : Fin 1) : Nat := bandRead16_1858 BandW38Read821858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW38Read821858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW38Read821858B i)) = BandW38Read821858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW38Read821858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW38Read821858A i t * BandW38Read821858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW38Read821858R i)) + 1009 * pack 67108864 (List.ofFn (BandW38Read821858Q i)) := by
  decide +kernel

theorem BandW38Read821858Exact (i : Fin 35) (j : Fin 1) :
    (∑ t : Fin 11, (BandW38Read821858A i t : ZMod 1009) * (BandW38Read821858B t j : ZMod 1009)) = (BandW38Read821858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW38Read821858AWords BandW38Read821858BWords BandW38Read821858RWords BandW38Read821858QWords
    BandW38Read821858BWordRead BandW38Read821858Packed i j

#print axioms BandW38Read821858Exact
end RectangularH3.LowDeficit.BAND
