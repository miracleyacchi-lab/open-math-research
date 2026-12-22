import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW21Read451858AWords : Array Nat := #[0x150bbedbc71082a7e678405a5993, 0x3ccb9dbda096bbf5a278a6d68f10, 0x1cf8fe54b650a77b4adb36af169a, 0x245b0717d8145bc2f811b4ed9477, 0x26352e59df858dc6be4ecf5a7140, 0x341dea147fce7c200e448c6555ad, 0x31652bbe9713a10c647ffab681d8, 0x3aed68afc2f41841a259d236ab96, 0x28d6098061d1ff04a3357849169f, 0x1a4349c44cbc974b8a4d8360ab86, 0x18b73408f409a569eb0672544d3e, 0x1ad1df3e932c39830b833a3b2ac7, 0x8f25d35d152c336bd8895303115, 0x39acd11b90d4e9b3d2da33e4d5ca, 0x3125ecd659a605690d308b80903c, 0x34a07dffe8323a9ba643e72ae081, 0x24615ac612a68051bfcff3703929, 0x38b44e1726875a96feab30d50a41, 0x19ac4d1bcf4a5eb2232b43294379, 0x1839c16558c475ecace9d5b716d5, 0x130ada4656d0d3c87e530dbb51ad, 0x70be2eba1f59bcb8c74a0c0bafb, 0x15a25caaa64c2d488712e02499d0, 0xd8b898e53983e88e35dcfd246f7, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW21Read451858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW21Read451858AWords i.val j.val
def BandW21Read451858BWords : Array Nat := #[0x10c000050, 0xe2c000107, 0x2ec000272, 0xd540003ad, 0x61c00026f, 0x29000024f, 0x5a800001a, 0xafc00004d, 0xeb00003bc, 0x1, 0x4000000]
def BandW21Read451858B (i : Fin 11) (j : Fin 2) : Nat := bandRead26_1858 BandW21Read451858BWords i.val j.val
def BandW21Read451858RWords : Array Nat := #[0x41d1d, 0xa6834, 0x3d8a0, 0xce91c, 0x99be1, 0x3f94c, 0xb0ca8, 0xaf462, 0xd1281, 0xe60d8, 0x3ffc5, 0x3f9f3, 0x5b828, 0xbab17, 0xa0c64, 0x2d16, 0x6733a, 0x35e39, 0x4bb97, 0x22330, 0x7c12c, 0xc35b1, 0xdb9c8, 0x5274f, 0x10c50, 0xe2d07, 0x2ee72, 0xd57ad, 0x61e6f, 0x2924f, 0x5a81a, 0xafc4d, 0xeb3bc, 0x1, 0x400]
def BandW21Read451858R (i : Fin 35) (j : Fin 2) : Nat := bandRead10_1858 BandW21Read451858RWords i.val j.val
def BandW21Read451858QWords : Array Nat := #[0xad60854, 0x8b60891, 0xd310c13, 0xb3d0a00, 0xa0308ba, 0x68605ea, 0x9b708dc, 0x80605ea, 0x74a07ea, 0x6f206b2, 0x59404bb, 0xc460bb3, 0x72d067e, 0x9a20aad, 0x426039c, 0xb2f094e, 0x7ce08f6, 0x83a0a53, 0x7dc0669, 0x7fc07a6, 0x7b105c1, 0x9cf0a36, 0x5370514, 0x5f606a6, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW21Read451858Q (i : Fin 35) (j : Fin 2) : Nat := bandRead16_1858 BandW21Read451858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW21Read451858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW21Read451858B i)) = BandW21Read451858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW21Read451858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW21Read451858A i t * BandW21Read451858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW21Read451858R i)) + 1009 * pack 67108864 (List.ofFn (BandW21Read451858Q i)) := by
  decide +kernel

theorem BandW21Read451858Exact (i : Fin 35) (j : Fin 2) :
    (∑ t : Fin 11, (BandW21Read451858A i t : ZMod 1009) * (BandW21Read451858B t j : ZMod 1009)) = (BandW21Read451858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW21Read451858AWords BandW21Read451858BWords BandW21Read451858RWords BandW21Read451858QWords
    BandW21Read451858BWordRead BandW21Read451858Packed i j

#print axioms BandW21Read451858Exact
end RectangularH3.LowDeficit.BAND
