import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW32Read691858AWords : Array Nat := #[0x139e3c09d3f34e0a7bac82010d90, 0xdd1324e535ee84397a9459f8e1c, 0x13fc526b1bea5d6800060914189a, 0x2e3377433bac87d5fcd4c6197bd2, 0x736fc4c6410653f3d8a5ab08b75, 0x863101835d6ae2c3acc0033a4de, 0x8a9ccc3bf36b86fb26d382c3d18, 0x3dd9e4bf81e37d865c922c932622, 0xfb52ed07b4793d4edbd85b9e919, 0x2187cd3f9facc3c37677a84b2f98, 0x1bb1fef5912c5e113c99e0b608a4, 0x359b390730e5cdce9f8c95b7a820, 0x204c386ebfd93f88210b03063009, 0x23e66cb9de159dcae0d60aef3f0, 0x1ab95c57536082236d7297477e22, 0x18355e08ef3b4132fb276c89589a, 0x338b8f3ca6a6c6ff775f93c4e4ec, 0x237791533163fe894e50d0bd149e, 0x2810a3432008d14e54807c06bb27, 0x27ccb6962158698107ec5a5dbb3, 0xaa19e562fed6db8f954875046e6, 0x144ebc9a3441b946fb9913fedc87, 0x301f7e014335e5860790269f4964, 0x3617a3b8f39adb9c74c176e4c908, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW32Read691858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW32Read691858AWords i.val j.val
def BandW32Read691858BWords : Array Nat := #[0xa10000071, 0x53c0002cd, 0x854000012, 0x5d40000f4, 0x58c000006, 0x71800025f, 0x7d400037c, 0x1700001fe, 0x5800000b2, 0x1, 0x4000000]
def BandW32Read691858B (i : Fin 11) (j : Fin 2) : Nat := bandRead26_1858 BandW32Read691858BWords i.val j.val
def BandW32Read691858RWords : Array Nat := #[0xd156b, 0xe247c, 0x55234, 0xa7563, 0xb7ee1, 0xa53a2, 0xdaf3c, 0xeb71e, 0x350dc, 0xafc44, 0x9a82, 0xd3ac1, 0x9e0d1, 0xe1cae, 0x6af95, 0x4b9dd, 0x23a4f, 0x703e3, 0x3f121, 0x37040, 0x53a7a, 0x6e1e3, 0x63641, 0x9010a, 0xa1071, 0x53ecd, 0x85412, 0x5d4f4, 0x58c06, 0x71a5f, 0x7d77c, 0x171fe, 0x580b2, 0x1, 0x400]
def BandW32Read691858R (i : Fin 35) (j : Fin 2) : Nat := bandRead10_1858 BandW32Read691858RWords i.val j.val
def BandW32Read691858QWords : Array Nat := #[0x68007a7, 0x7de07ad, 0x4c305d4, 0x8d6079d, 0x6690396, 0x4860556, 0x8ad08b9, 0x7d5068f, 0x4f40513, 0x8ee076c, 0x78207ff, 0x65106ac, 0x3b20678, 0x87c0840, 0x61a04e1, 0x6ed07a4, 0x6c60674, 0x63d0784, 0x7b7039f, 0x686057f, 0x6c70610, 0x58a0553, 0x8100829, 0x7ed0791, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW32Read691858Q (i : Fin 35) (j : Fin 2) : Nat := bandRead16_1858 BandW32Read691858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW32Read691858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW32Read691858B i)) = BandW32Read691858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW32Read691858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW32Read691858A i t * BandW32Read691858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW32Read691858R i)) + 1009 * pack 67108864 (List.ofFn (BandW32Read691858Q i)) := by
  decide +kernel

theorem BandW32Read691858Exact (i : Fin 35) (j : Fin 2) :
    (∑ t : Fin 11, (BandW32Read691858A i t : ZMod 1009) * (BandW32Read691858B t j : ZMod 1009)) = (BandW32Read691858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW32Read691858AWords BandW32Read691858BWords BandW32Read691858RWords BandW32Read691858QWords
    BandW32Read691858BWordRead BandW32Read691858Packed i j

#print axioms BandW32Read691858Exact
end RectangularH3.LowDeficit.BAND
