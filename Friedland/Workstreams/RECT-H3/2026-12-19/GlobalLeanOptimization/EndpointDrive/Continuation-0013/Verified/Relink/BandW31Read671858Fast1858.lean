import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW31Read671858AWords : Array Nat := #[0x2f9afc39130cb7cdf85957a195e9, 0x3e22cddcc3074d7544bbf3d28def, 0x3c50f4e89358b5710c9b60e06fcd, 0x26ba1ee0b434c83468eb5834f827, 0x349a1799ab8da743c3b6565addfd, 0x18830ef7dcc8fb8b8850559bb019, 0x236710adb231bdcb23cf55741926, 0x3acd99a106ef7dfe56f85a5e1761, 0x386bf85fb85c7669a81837cd8011, 0xd42d65a982844f6085a72a67fa9, 0x1d82d7399d1f8cb47dd5284ec9b9, 0x295dce65b7f715ff1e67faec8144, 0x2061c5918150b51a2b1b3a5890e, 0x3a78bc6dca8add9cbd64938ea6b9, 0x11b1328dd914ec9dd23d94e3f03f, 0x17cf43b82479b08227c351fcad66, 0xc2a1f04c23e824275f8a2be69b0, 0xf08b4aa55fdf86060ed30fa80b8, 0xa182031eb181dbc7af8e9ccd461, 0x291c61b8fdffe952042d57f90c4, 0x123b9da62e1162b9b5cdb53a639b, 0x262f5324185676b70dfc0365a4e9, 0x29f601b4a96509f568b3edc5ca21, 0x20f6c45f003ea1af672033402512, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW31Read671858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW31Read671858AWords i.val j.val
def BandW31Read671858BWords : Array Nat := #[0xd500002f10000fa00002a7, 0xa580002da0000064000014, 0xe3c0000ef00003c80002ad, 0xf7c0001880000324000198, 0xea40001810000c78000126, 0xa8800000700003e8000124, 0x4400002170000a48000392, 0x1, 0x4000000, 0x10000000000000, 0x40000000000000000000]
def BandW31Read671858B (i : Fin 11) (j : Fin 4) : Nat := bandRead26_1858 BandW31Read671858BWords i.val j.val
def BandW31Read671858RWords : Array Nat := #[0xebd5897114, 0x46ef8bd8f2, 0xe92bed82c8, 0x97f8f4250d, 0xec56b2f5e2, 0xa14acec3a, 0xc630b7f4c0, 0xa665878475, 0xa8050d02a, 0xd238079770, 0xc67457846f, 0x9a463ad964, 0xbf4a516160, 0xb7a551ee7b, 0xd325ebe561, 0xd1c9bde6b5, 0x227c727112, 0xde678cd0ab, 0x53dd54b7ed, 0x5d90b19753, 0xf90ea80c68, 0x943077ecdd, 0x1a0c523bb9, 0x4c2fcd59af, 0xd52f1fa2a7, 0xa5ada06414, 0xe3cef3caad, 0xf7d8832598, 0xea581c7926, 0xa88073e924, 0x44217a4b92, 0x1, 0x400, 0x100000, 0x40000000]
def BandW31Read671858R (i : Fin 35) (j : Fin 4) : Nat := bandRead10_1858 BandW31Read671858RWords i.val j.val
def BandW31Read671858QWords : Array Nat := #[0x7eb03ca051704b7, 0xb67048e056c0674, 0x9d0059106ea0708, 0x88e04b704420657, 0xc7306c906ec05e2, 0x9ce04a8049d03eb, 0xc15060a077d07bd, 0xfc3097409400968, 0x8e0050d03ed0530, 0xbc9075108430871, 0xc86071905860722, 0xcdb07bc079e0887, 0xb3104f805410688, 0xa7c063e0543052e, 0x71f02fc03d80416, 0xa520786066d06ed, 0xd4508e607b008ab, 0xb8406cf05960855, 0xbbd05bc04100628, 0x973059f047b051d, 0xd3b07d6074d07b6, 0xa15053305840505, 0xbae062f06a107c3, 0x8ce0527074607c1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW31Read671858Q (i : Fin 35) (j : Fin 4) : Nat := bandRead16_1858 BandW31Read671858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW31Read671858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW31Read671858B i)) = BandW31Read671858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW31Read671858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW31Read671858A i t * BandW31Read671858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW31Read671858R i)) + 1009 * pack 67108864 (List.ofFn (BandW31Read671858Q i)) := by
  decide +kernel

theorem BandW31Read671858Exact (i : Fin 35) (j : Fin 4) :
    (∑ t : Fin 11, (BandW31Read671858A i t : ZMod 1009) * (BandW31Read671858B t j : ZMod 1009)) = (BandW31Read671858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW31Read671858AWords BandW31Read671858BWords BandW31Read671858RWords BandW31Read671858QWords
    BandW31Read671858BWordRead BandW31Read671858Packed i j

#print axioms BandW31Read671858Exact
end RectangularH3.LowDeficit.BAND
