import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW5Read101858AWords : Array Nat := #[0x1c96f407c31494314d0677d280cd, 0x38f1e8e73e86521ad670126e48f, 0x252101bd4b7c1f62b8941315c28b, 0x1d5ca427793a8708fd78617e27cf, 0x339dbcbd27ec7d25f861404ad7c9, 0x33a4d91c06f7fa1f9c9cd8313f7f, 0x2a785951445fa78b74411cf8a5ed, 0x1ead0cf21c88d08d2f0866a1f5b3, 0x89f52bcadee489925d21d8faecd, 0x14833b7abfcf76e3f4737ec3116, 0x2857a5f2ff93d1200a671060565, 0xbc7bc8ae51fce9f01a342e5f7d6, 0x36192e037b3a9c32cdbc66358f34, 0x381a37b32afdd2f860ad011191da, 0x3bd8f68a0bd3cb533d56456e89f7, 0x2eb2113e08e13db78abd047ac1e5, 0xa690a2333e2dd27d286b2f323dc, 0x2d7e6b662f97aa291ed47ead5da4, 0x1a742f9472e2d1976f87ecc9191a, 0x19fe80119e5968eaa91fc44df580, 0x2a7823678b61c3ef061a36fa3af5, 0x204e871fe1213e8c7e789978b044, 0x17362082a3c32e87cd87a4dcf8ed, 0x1f39512408f13baddf7e8d5f16e3, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW5Read101858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW5Read101858AWords i.val j.val
def BandW5Read101858BWords : Array Nat := #[0x1be, 0xd8, 0x397, 0x29c, 0x376, 0xf7, 0x1eb, 0x77, 0x3d2, 0x340, 0x1]
def BandW5Read101858B (i : Fin 11) (j : Fin 1) : Nat := bandRead26_1858 BandW5Read101858BWords i.val j.val
def BandW5Read101858RWords : Array Nat := #[0x2a, 0x3d, 0x7f, 0x296, 0x34f, 0x110, 0x1b5, 0x1a, 0x16e, 0x2af, 0x235, 0x14a, 0x3d, 0x1e, 0x70, 0x1a2, 0x5f, 0xef, 0x39, 0x2fc, 0x13d, 0x3cf, 0x2da, 0x30a, 0x1be, 0xd8, 0x397, 0x29c, 0x376, 0xf7, 0x1eb, 0x77, 0x3d2, 0x340, 0x1]
def BandW5Read101858R (i : Fin 35) (j : Fin 1) : Nat := bandRead10_1858 BandW5Read101858RWords i.val j.val
def BandW5Read101858QWords : Array Nat := #[0x793, 0xa90, 0xb3c, 0xba4, 0xac7, 0xc30, 0xb36, 0x824, 0xefe, 0xeee, 0xd41, 0xae7, 0xee4, 0xaea, 0xb50, 0xa39, 0xf69, 0xfe0, 0xda3, 0x8fa, 0xe67, 0xc0a, 0xafa, 0xb0b, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW5Read101858Q (i : Fin 35) (j : Fin 1) : Nat := bandRead16_1858 BandW5Read101858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW5Read101858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW5Read101858B i)) = BandW5Read101858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW5Read101858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW5Read101858A i t * BandW5Read101858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW5Read101858R i)) + 1009 * pack 67108864 (List.ofFn (BandW5Read101858Q i)) := by
  decide +kernel

theorem BandW5Read101858Exact (i : Fin 35) (j : Fin 1) :
    (∑ t : Fin 11, (BandW5Read101858A i t : ZMod 1009) * (BandW5Read101858B t j : ZMod 1009)) = (BandW5Read101858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW5Read101858AWords BandW5Read101858BWords BandW5Read101858RWords BandW5Read101858QWords
    BandW5Read101858BWordRead BandW5Read101858Packed i j

#print axioms BandW5Read101858Exact
end RectangularH3.LowDeficit.BAND
