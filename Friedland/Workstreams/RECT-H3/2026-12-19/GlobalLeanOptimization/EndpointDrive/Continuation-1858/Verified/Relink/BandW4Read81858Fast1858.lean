import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW4Read81858AWords : Array Nat := #[0x2c9ae5cca8d98ec76be4c8a14797, 0x351148451198190051c2c7b4327d, 0x298f0b89d12f120eb3fb842782d1, 0x128e02bd9131ce110368e610dac0, 0x39dcfca1e1d2162472a2f8ba46b4, 0x1cb32f873e9efc46f429a713fca6, 0x2d1f664669fe619a9e1c0b839ba2, 0x14477c0a0bfce2c9350c5ae6c293, 0x2706aada9d7d86a94fd06c31c008, 0xeb2d4be6965f0ad17b29a3ebeba, 0x2e8c29ea7c554ba53c046bb74fe1, 0x33425e62e3e7d9cc0d6b8b40db71, 0x20d0f46d279c3614e43a972cba3f, 0x285340c2b35ccf3baff83ce4a440, 0x2d4e8bca5c2792795911ae243c94, 0x15991fe4fa0aa1b620a82a1e6f58, 0x1758c4325fa00498d2d4796a98a6, 0x62b27a22760ec836440ef3cdcbc, 0x31a12937d8594914711937b0f71f, 0x37b7d5414fed9c250f63607f2566, 0x17a070af2e55e9ab6a344e1484e1, 0xafb0ba4e39308e351a5c5cdc4df, 0x236711cb5a5e38e79a3d1ffa4b45, 0x37f943ece948ab6b2d7320aede38, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW4Read81858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW4Read81858AWords i.val j.val
def BandW4Read81858BWords : Array Nat := #[0x3ea0000abc000373, 0x2180000ce4000311, 0x3d60000cfc0003d9, 0xe9000050000004c, 0x10b000079800026f, 0x2900000f38000031, 0x1850000ddc000212, 0x22c0000b2000000d, 0x1, 0x4000000, 0x10000000000000]
def BandW4Read81858B (i : Fin 11) (j : Fin 3) : Nat := bandRead26_1858 BandW4Read81858BWords i.val j.val
def BandW4Read81858RWords : Array Nat := #[0x8e24205, 0x13628f85, 0xb3e2b3c, 0x2cd61853, 0x36d2a909, 0x1889314f, 0x3514c6f8, 0x3b8213aa, 0x4c5b125, 0x3198f06f, 0x4dbeef5, 0x2171b20c, 0x10458015, 0xc8284e8, 0x3941d3ce, 0x123cf89e, 0x1dfd7ad4, 0x2c41998e, 0x3b54e6a4, 0x28f6c092, 0x211dd4c4, 0x367855bf, 0x1146964, 0x1cfa5473, 0x3eaabf73, 0x218ce711, 0x3d6cffd9, 0xe95004c, 0x10b79a6f, 0x290f3831, 0x185dde12, 0x22cb200d, 0x1, 0x400, 0x100000]
def BandW4Read81858R (i : Fin 35) (j : Fin 3) : Nat := bandRead10_1858 BandW4Read81858RWords i.val j.val
def BandW4Read81858QWords : Array Nat := #[0xa750cc10758, 0x67a07c004c9, 0x8ef0b9807c0, 0xa890cbd077a, 0xb940cd80900, 0x7c20a3e06c7, 0x8400a2e0851, 0x778094e07ff, 0x7f80b090640, 0x91e0b080902, 0xb4c0c58091c, 0x9210ab7057e, 0x7c8097d077a, 0xb260e7c0891, 0x68208280658, 0xba60cff0a3b, 0x8dd0aed0802, 0x9990cc5096f, 0xac40b7c0799, 0x9c50d080894, 0x5ea08300585, 0x8600bd106d0, 0xaae0ccf0a39, 0xb7d0e200964, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW4Read81858Q (i : Fin 35) (j : Fin 3) : Nat := bandRead16_1858 BandW4Read81858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW4Read81858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW4Read81858B i)) = BandW4Read81858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW4Read81858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW4Read81858A i t * BandW4Read81858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW4Read81858R i)) + 1009 * pack 67108864 (List.ofFn (BandW4Read81858Q i)) := by
  decide +kernel

theorem BandW4Read81858Exact (i : Fin 35) (j : Fin 3) :
    (∑ t : Fin 11, (BandW4Read81858A i t : ZMod 1009) * (BandW4Read81858B t j : ZMod 1009)) = (BandW4Read81858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW4Read81858AWords BandW4Read81858BWords BandW4Read81858RWords BandW4Read81858QWords
    BandW4Read81858BWordRead BandW4Read81858Packed i j

#print axioms BandW4Read81858Exact
end RectangularH3.LowDeficit.BAND
