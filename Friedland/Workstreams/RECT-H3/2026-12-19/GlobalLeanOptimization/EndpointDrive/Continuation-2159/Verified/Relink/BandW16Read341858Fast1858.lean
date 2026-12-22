import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW16Read341858AWords : Array Nat := #[0x39a575a9040b8e2166591a65fc69, 0x26222df4b6aa5ab1bec5e2e10b18, 0x393691eb402e8c3cd92934ee321d, 0x2bb6c34b20a026fd0a9ef7acc525, 0x2c8dd4078067f84e57cb239600ac, 0x281bd46b657ebcf2cd39435f738a, 0x211eecbdccbd05de45683f0eec1, 0xc42c58a800a5be3b4a8783a9601, 0x19f4b5701133d23b4b8a2a21c763, 0x24724b3a13890e3b1625f505cdf1, 0x37df13b05706c766ffb4c18469b0, 0x19c158294e37bb442e1b5a1bb772, 0x14f4f4316d75052501b68e9a07d5, 0x14364a1b65fd4a9f2f945a123a3, 0x28041eba8d924cd14d69dace7d83, 0x106dc39ba2521556732547a921c7, 0x1bb8cda0b8d31d682d94c3ed8721, 0x15b6fa0570f45a4a46650df0c4a2, 0x68fae9231553498bb3109bc0148, 0x15f8b2c2f8d4b5e0310382fdd71d, 0xa10775aac4f84d864a41f617180, 0xb9aa6f08b8012b5d02c36464697, 0x3b5a6adb2ff8fd92b3add76164ff, 0x5287666534e7cfa7a3ae9a9cf07, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW16Read341858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW16Read341858AWords i.val j.val
def BandW16Read341858BWords : Array Nat := #[0x88, 0x2ce, 0xbf, 0x2fe, 0x5b, 0x311, 0x32d, 0x2d, 0x93, 0x1a5, 0x1]
def BandW16Read341858B (i : Fin 11) (j : Fin 1) : Nat := bandRead26_1858 BandW16Read341858BWords i.val j.val
def BandW16Read341858RWords : Array Nat := #[0x363, 0x2d1, 0x11, 0x375, 0x1d9, 0xd3, 0x157, 0x1, 0x23, 0x2d3, 0x2a1, 0x2ea, 0x12d, 0x3e, 0x218, 0x2a1, 0xb8, 0x13d, 0x357, 0x3aa, 0x119, 0x294, 0x274, 0x10d, 0x88, 0x2ce, 0xbf, 0x2fe, 0x5b, 0x311, 0x32d, 0x2d, 0x93, 0x1a5, 0x1]
def BandW16Read341858R (i : Fin 35) (j : Fin 1) : Nat := bandRead10_1858 BandW16Read341858RWords i.val j.val
def BandW16Read341858QWords : Array Nat := #[0x6c1, 0x85d, 0x9bb, 0x93e, 0x95c, 0xb3c, 0x334, 0x894, 0x6f5, 0x696, 0x764, 0x868, 0x904, 0x6f8, 0x8ce, 0x6a2, 0x981, 0x786, 0x712, 0x6a3, 0x530, 0x4f4, 0xa01, 0x81a, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW16Read341858Q (i : Fin 35) (j : Fin 1) : Nat := bandRead16_1858 BandW16Read341858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW16Read341858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW16Read341858B i)) = BandW16Read341858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW16Read341858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW16Read341858A i t * BandW16Read341858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW16Read341858R i)) + 1009 * pack 67108864 (List.ofFn (BandW16Read341858Q i)) := by
  decide +kernel

theorem BandW16Read341858Exact (i : Fin 35) (j : Fin 1) :
    (∑ t : Fin 11, (BandW16Read341858A i t : ZMod 1009) * (BandW16Read341858B t j : ZMod 1009)) = (BandW16Read341858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW16Read341858AWords BandW16Read341858BWords BandW16Read341858RWords BandW16Read341858QWords
    BandW16Read341858BWordRead BandW16Read341858Packed i j

#print axioms BandW16Read341858Exact
end RectangularH3.LowDeficit.BAND
