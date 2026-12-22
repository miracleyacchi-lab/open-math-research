import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW15Read321858AWords : Array Nat := #[0x99b9730fa6150064460a8cc99be, 0xaab01be84ca6d25ea475fb5e6f9, 0x3ecd9982a7cb22b2e9031a38f283, 0x1ad56647819d95df21ac2e9ec93b, 0x3dc3220f703ee6ef979651c3e11d, 0x28975775d6b69962691bc8b5fc49, 0x10628848b0214c458863e854e228, 0xa927fbff74c1077dedbef413320, 0x1ab839abe133239564b0062d093d, 0x2a4180f26792edf5004a0048d99d, 0x3ae91a46ae6ab24dd809f339d985, 0x22accd92e0d6322afd1a7a91fa60, 0x3669449b577d0281e315a47722d7, 0x56520af44f564879b3ba9803192, 0x25b803986c54a312939ecb6dc906, 0x30fd4fe6cc9b0b4c1b130de98a37, 0x21dec427d35e6981a3dd7769710f, 0xb85dcd5b5b65d2afa71fa5a4db5, 0x30282569c6766ebd28cb354d583, 0x1dddbd76de7329c3ce4e6a4d34b8, 0x21e22523e3d848d9985e39284f1e, 0xc6bbcc693f6124ef41737c056ef, 0x1171fe81ab502f5982e9ac868841, 0x3c68d6f5b55c57e88dd21321d952, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW15Read321858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW15Read321858AWords i.val j.val
def BandW15Read321858BWords : Array Nat := #[0x9f00005a000007c, 0x1c900004e800001f, 0xf200001c40002bf, 0x3da00001ec00039e, 0x32e0000bd00002d4, 0x320000088c000360, 0x26e0000b98000214, 0x1bd0000c240000da, 0x1, 0x4000000, 0x10000000000000]
def BandW15Read321858B (i : Fin 11) (j : Fin 3) : Nat := bandRead26_1858 BandW15Read321858BWords i.val j.val
def BandW15Read321858RWords : Array Nat := #[0x331a94e5, 0x23818d50, 0x2a0b7659, 0x5799fe9, 0x3eca1e3f, 0x1d8119f7, 0xf0b1086, 0x2fd1229a, 0x20f70293, 0x278ec765, 0x37b3d9a0, 0x29d08ab3, 0x39bc2cd4, 0xbfdf9c3, 0x3da61812, 0xedfb36, 0x1e958df0, 0x88d3e53, 0x217d0772, 0x2088306, 0x136af579, 0xddad098, 0x1d3c8e51, 0x358eafc8, 0x9f5a07c, 0x1c94e81f, 0xf21c6bf, 0x3da1ef9e, 0x32ebd2d4, 0x32088f60, 0x26eb9a14, 0x1bdc24da, 0x1, 0x400, 0x100000]
def BandW15Read321858R (i : Fin 35) (j : Fin 3) : Nat := bandRead10_1858 BandW15Read321858RWords i.val j.val
def BandW15Read321858QWords : Array Nat := #[0x89f0850070b, 0x829072b07ca, 0x65006db0528, 0xae9084c09ab, 0xaa308f9099a, 0x8a908d9071e, 0x92e081308e7, 0xa11087209b5, 0x9cd086b0740, 0x76706280603, 0x70f07700671, 0x71e07b80754, 0x7190778067e, 0x82207920866, 0x88a066a068e, 0x6b406fa054c, 0xb4608600ab5, 0xc660aba0bd0, 0xabe09070a84, 0xbf10aed0a67, 0x944089508e3, 0x7a0084b0803, 0xb12075d0ad8, 0x843061d07a7, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW15Read321858Q (i : Fin 35) (j : Fin 3) : Nat := bandRead16_1858 BandW15Read321858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW15Read321858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW15Read321858B i)) = BandW15Read321858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW15Read321858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW15Read321858A i t * BandW15Read321858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW15Read321858R i)) + 1009 * pack 67108864 (List.ofFn (BandW15Read321858Q i)) := by
  decide +kernel

theorem BandW15Read321858Exact (i : Fin 35) (j : Fin 3) :
    (∑ t : Fin 11, (BandW15Read321858A i t : ZMod 1009) * (BandW15Read321858B t j : ZMod 1009)) = (BandW15Read321858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW15Read321858AWords BandW15Read321858BWords BandW15Read321858RWords BandW15Read321858QWords
    BandW15Read321858BWordRead BandW15Read321858Packed i j

#print axioms BandW15Read321858Exact
end RectangularH3.LowDeficit.BAND
