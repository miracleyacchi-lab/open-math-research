import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW26Read561858AWords : Array Nat := #[0x11893bd24f703e5643f44ca1ad2f, 0x147992c9be4038ce3c0c72492852, 0x32932fa3ecb6e10ce7006269034e, 0xe18f80d2eb5c75a169813a9af05, 0x2e7efe37a1cd85d8a3ddf35f5c45, 0x2dc355f746464128c1c923ca0e21, 0x4e9763791cff27437e885fcb9bb, 0x30e913c73afee459392402faefa1, 0x3ac36a1b27e5f91537e5d9e131a0, 0x7079096dc197c15577e02905d2f, 0x2aee7d2110380f4eae6ffcde9931, 0x8f4bf80915733374b5131b725c2, 0x2b634c76fb84c86d5482e47b87b5, 0x14be0fab6430b96909ce48f1ecdf, 0x29a056beed1e32f12e1e1909d75d, 0x2f0ae64850a8ebb76718687cc0e8, 0x35e76055aeb3864b1d5a7e885359, 0x395c1357cf21911a986a471dd05, 0xf46c025d0a8bc729fdad87cef2e, 0x1e75aab18dafeb805a2d5d25f357, 0x12a42d3d7d28b5bf03c51ad91a86, 0x1811de8013cdbb0e33ea8bdb0fad, 0x396ca4c06e82ce5dcf6363ed9361, 0x33c1f2021a7b78bcebf33c4eb14f, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW26Read561858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW26Read561858AWords i.val j.val
def BandW26Read561858BWords : Array Nat := #[0x2300001dc0002cc, 0x2cf00001ec000255, 0x28d0000058000171, 0x1a00000714000233, 0x2700000bc400031a, 0x3c4000051c0000e2, 0x2520000d400003d1, 0x29f000073c00032d, 0x1, 0x4000000, 0x10000000000000]
def BandW26Read561858B (i : Fin 11) (j : Fin 3) : Nat := bandRead26_1858 BandW26Read561858BWords i.val j.val
def BandW26Read561858RWords : Array Nat := #[0x1c21ed2d, 0x2f84ad21, 0x332b93b0, 0x112f3fc4, 0xb95133d, 0x1204d8b4, 0xed6e93f, 0x23e05149, 0x353a566d, 0x329890be, 0x1b44535b, 0x1d9d3b22, 0x2b766858, 0x26cb625, 0xfa15572, 0x17b5467e, 0x3a426679, 0x18234d58, 0x3a227b65, 0x13920059, 0x9669326, 0x3d71e12c, 0x319897b8, 0x3db98776, 0x231decc, 0x2cf1ee55, 0x28d05971, 0x1a071633, 0x270bc71a, 0x3c451ce2, 0x252d43d1, 0x29f73f2d, 0x1, 0x400, 0x100000]
def BandW26Read561858R (i : Fin 35) (j : Fin 3) : Nat := bandRead10_1858 BandW26Read561858RWords i.val j.val
def BandW26Read561858QWords : Array Nat := #[0x9d707df0a01, 0x938043a077f, 0x865060c0b88, 0x91b070d0b3c, 0xa3804f20940, 0x64f0381077d, 0x6e204790861, 0x72406020a53, 0x78605cb082f, 0x7f405ee0817, 0xd5c07c00bec, 0x90706090a26, 0xa1e057b0b47, 0x7c8066e0874, 0x81405580a94, 0xb5606ef0a7c, 0xbd708280def, 0x90906ab096b, 0xd1008ef0e7a, 0x8d705a809e9, 0xa1707bd0c31, 0x8ca05d409fc, 0xa6c050209df, 0xbc707170bbc, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW26Read561858Q (i : Fin 35) (j : Fin 3) : Nat := bandRead16_1858 BandW26Read561858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW26Read561858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW26Read561858B i)) = BandW26Read561858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW26Read561858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW26Read561858A i t * BandW26Read561858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW26Read561858R i)) + 1009 * pack 67108864 (List.ofFn (BandW26Read561858Q i)) := by
  decide +kernel

theorem BandW26Read561858Exact (i : Fin 35) (j : Fin 3) :
    (∑ t : Fin 11, (BandW26Read561858A i t : ZMod 1009) * (BandW26Read561858B t j : ZMod 1009)) = (BandW26Read561858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW26Read561858AWords BandW26Read561858BWords BandW26Read561858RWords BandW26Read561858QWords
    BandW26Read561858BWordRead BandW26Read561858Packed i j

#print axioms BandW26Read561858Exact
end RectangularH3.LowDeficit.BAND
