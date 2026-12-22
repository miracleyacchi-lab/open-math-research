import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW9Read191858AWords : Array Nat := #[0x23162b3f24c645ccddb9d13309c1, 0x229acfdd38be86a35caa1b73116c, 0xa5a1ae3bf77b24b6cb818719bd4, 0x1a8f1c52e2e348399f1639f0644, 0x1d432ea1c3045f44703e0c73c7e6, 0x1f48c0f88cb927de50b7a8fd20e7, 0x13cf23ecf5a1d57fa662fe631eb9, 0x3bd342e9d5456eab6a29b55a179d, 0x398a9e062525d640394ff710d398, 0x2e691b34e3c8aeee6c12faa80029, 0x28a3201a3542373127eae01aa6ed, 0xefbe487aea899112f11952d6dea, 0x27d7d3eb6b19c0b343d6b26cbf16, 0x2861ba1f086535fe000b1a4c245a, 0x1b2ed25c5a1db822c76639151995, 0x28e128034ef6a03ed286ab92c022, 0x205281b09b2aaeaecf1ea87c869d, 0x20536203ae0ede0d8b0833c3f0f5, 0x1962128fd902dbc9999fe1a8a1e2, 0x39f216c33cd07de52849d55acad2, 0x135b897fe99b23b557ec5073235f, 0x218c853ecedc3397ac4fa10badfc, 0x3e109df3744e553c70a1b960a60a, 0x16c563c5a5e61e1693b809f84db7, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW9Read191858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW9Read191858AWords i.val j.val
def BandW9Read191858BWords : Array Nat := #[0x80800013900000c000016a, 0x7140003180000d84000023, 0xe3800019a0000e440003bc, 0x9a80001fa000093c000382, 0x72c00037200000400000b5, 0x9c40003c60000d0400014b, 0x3680001d200000b80002eb, 0x1, 0x4000000, 0x10000000000000, 0x40000000000000000000]
def BandW9Read191858B (i : Fin 11) (j : Fin 4) : Nat := bandRead26_1858 BandW9Read191858BWords i.val j.val
def BandW9Read191858RWords : Array Nat := #[0x6b361dd8a6, 0x4bd771e5c6, 0xcec5b9840, 0x2f03c0a969, 0x75d4692481, 0xeebdd46125, 0xe755067d17, 0xe441aea4b1, 0x4582696fef, 0xc9fb6e820f, 0x6b369af028, 0x8855ce77ac, 0x8317b79684, 0xc36b12d56c, 0x93717aaf9a, 0xac3a6f9139, 0x3bfd1893b0, 0x907ba6a62a, 0x2e8aae599f, 0xdb2188711f, 0x51d7443526, 0x8bbce6a793, 0xd2e0e4ad93, 0xb7b914395, 0x809390c16a, 0x71718d8423, 0xe399ae47bc, 0x9a9fa93f82, 0x72f72040b5, 0x9c7c6d054b, 0x369d20baeb, 0x1, 0x400, 0x100000, 0x40000000]
def BandW9Read191858R (i : Fin 35) (j : Fin 4) : Nat := bandRead10_1858 BandW9Read191858RWords i.val j.val
def BandW9Read191858QWords : Array Nat := #[0x55b055a04a2052d, 0x7a40966056f0890, 0x7ee08b5044608c6, 0xa1c0c0008aa098e, 0x65306e9056f0490, 0x9090ae208ac091e, 0x929094b068408be, 0xa450b6d08d2072f, 0x75f0615059707f7, 0x7fe0931085a05eb, 0x868087007e30734, 0x654084706530521, 0x9d50a2d07f50904, 0x577077f05940482, 0x87e08f8072207f2, 0x62d06d604890793, 0x96f0bba0891078b, 0x700079506db05ab, 0x7f108ae07c40659, 0x77408eb07420580, 0x6ce06c504c9074c, 0x78c093f06110621, 0x71805870616078d, 0x7fe0a92072a0736, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW9Read191858Q (i : Fin 35) (j : Fin 4) : Nat := bandRead16_1858 BandW9Read191858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW9Read191858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW9Read191858B i)) = BandW9Read191858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW9Read191858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW9Read191858A i t * BandW9Read191858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW9Read191858R i)) + 1009 * pack 67108864 (List.ofFn (BandW9Read191858Q i)) := by
  decide +kernel

theorem BandW9Read191858Exact (i : Fin 35) (j : Fin 4) :
    (∑ t : Fin 11, (BandW9Read191858A i t : ZMod 1009) * (BandW9Read191858B t j : ZMod 1009)) = (BandW9Read191858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW9Read191858AWords BandW9Read191858BWords BandW9Read191858RWords BandW9Read191858QWords
    BandW9Read191858BWordRead BandW9Read191858Packed i j

#print axioms BandW9Read191858Exact
end RectangularH3.LowDeficit.BAND
