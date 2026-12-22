import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW27Read581858AWords : Array Nat := #[0x151fc3e0420a8d0026d0aad06eae, 0x303a403454f7fad0dd1770c93d2, 0x1dab998db0dbcd5825b2051d780d, 0x2274c3d82049b3a05490d8b4b6b6, 0x198deba4ac0ece323e996cb70281, 0xa2142ea59067413635d7419cbda, 0x362423cf6cb2773ad1155d8d8517, 0x39d17310c2ec92bb2658eaac3682, 0xf0038df71a29c67dc0849ba4adf, 0xb5ba9570ce3b3d5372cbd858504, 0x3571fa0c51d85eda4b010d03ceeb, 0xd4fb9edefcfb42d58350a61d518, 0x3b85c6e578409c852a29de98db91, 0x1a8f680f5a482b7a480f95b31f61, 0x291484b5534019fe98e57af21f9a, 0x1d0fb18e3537b47aed93a6c214d6, 0xf8a763cc35825412ff44415f6ba, 0x2e8e90b165b1c96e18ef7d9c9c9f, 0x3ce33cbf6641c1719792ed455cb, 0x2ded32329983c4e09d1de60e0139, 0x3cfa52175c838bc67d232cb734fd, 0x3e20fbea30218537d87a38a27130, 0x2d7796a382f350c4e6ad2e9cf60, 0x4d0f63fb46920aadeb6606096c, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW27Read581858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW27Read581858AWords i.val j.val
def BandW27Read581858BWords : Array Nat := #[0xa2, 0x252, 0x46, 0xf4, 0x216, 0xcd, 0x28a, 0x79, 0x351, 0x209, 0x1]
def BandW27Read581858B (i : Fin 11) (j : Fin 1) : Nat := bandRead26_1858 BandW27Read581858BWords i.val j.val
def BandW27Read581858RWords : Array Nat := #[0x31a, 0xa1, 0x388, 0x1ba, 0x1d3, 0x2d2, 0xfd, 0x304, 0x38d, 0xb5, 0x2b4, 0x69, 0x9, 0x1fc, 0x2a7, 0x18, 0x3d, 0x3b2, 0x10d, 0x366, 0x3c0, 0x16d, 0x289, 0xc4, 0xa2, 0x252, 0x46, 0xf4, 0x216, 0xcd, 0x28a, 0x79, 0x351, 0x209, 0x1]
def BandW27Read581858R (i : Fin 35) (j : Fin 1) : Nat := bandRead10_1858 BandW27Read581858RWords i.val j.val
def BandW27Read581858QWords : Array Nat := #[0x80b, 0x613, 0x7b0, 0x670, 0x9e3, 0x7ac, 0xa34, 0x972, 0x715, 0x657, 0x62a, 0x658, 0x6d9, 0x57a, 0x53a, 0x89e, 0x7b7, 0x95e, 0xac6, 0x718, 0x6dd, 0x86a, 0x70b, 0x8f5, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW27Read581858Q (i : Fin 35) (j : Fin 1) : Nat := bandRead16_1858 BandW27Read581858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW27Read581858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW27Read581858B i)) = BandW27Read581858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW27Read581858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW27Read581858A i t * BandW27Read581858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW27Read581858R i)) + 1009 * pack 67108864 (List.ofFn (BandW27Read581858Q i)) := by
  decide +kernel

theorem BandW27Read581858Exact (i : Fin 35) (j : Fin 1) :
    (∑ t : Fin 11, (BandW27Read581858A i t : ZMod 1009) * (BandW27Read581858B t j : ZMod 1009)) = (BandW27Read581858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW27Read581858AWords BandW27Read581858BWords BandW27Read581858RWords BandW27Read581858QWords
    BandW27Read581858BWordRead BandW27Read581858Packed i j

#print axioms BandW27Read581858Exact
end RectangularH3.LowDeficit.BAND
