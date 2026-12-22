import Band91SharedProduct1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open scoped BigOperators

def BandW10Read211858AWords : Array Nat := #[0x16c9b2f291ab09a6e7c5740b499c, 0x23a8ed84cc3d82a983681a82c248, 0x2744818a3da9e940aee05bd107af, 0x38db12ae35862b0b2dc806ff8a35, 0x28533c9e78ec6e54e0c70d46e8e, 0x374802783449c8e05f5e58a23103, 0x13adecb6e18e9ac0e4b2dc42d21d, 0x299bd0a8edda4753684d68dc5a6, 0x7b1bfe6931117d8f1f754474a98, 0x1d3e46cba19c81db7ea76204f55e, 0x18a444144d450214b863de6d8394, 0x7ebf92a3d9d83013055e94715a7, 0x81aaac93f38fb94365d3532b297, 0x26340f68437ac0fa9ba331ebcca5, 0x14c3da8ef3ae7a964f47a7def24f, 0x3ae2d5e373f75924f79b94206f38, 0x29c3e758be1e6d7a923abd32f26, 0x30ef2afc91c30b31526495e113a4, 0x2b0c9ae145b6e5ba7e8ee72dfdfc, 0x9868d3b9c59397d852b601bb8c0, 0xc85cfde11addb9acdb7ce50c97e, 0x140168705596c0940fec1f7f1338, 0x60112895695322b3b473b35a101, 0xfb5efec562073324cce41153bce, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000, 0x10000000000000000000000000]
def BandW10Read211858A (i : Fin 35) (j : Fin 11) : Nat := bandRead10_1858 BandW10Read211858AWords i.val j.val
def BandW10Read211858BWords : Array Nat := #[0x8d0000087, 0xc7c0002f3, 0xbf8000184, 0x36400028a, 0x3740001cc, 0x7a800006a, 0x20800009c, 0x6b40000e7, 0xe3c000054, 0x1, 0x4000000]
def BandW10Read211858B (i : Fin 11) (j : Fin 2) : Nat := bandRead26_1858 BandW10Read211858BWords i.val j.val
def BandW10Read211858RWords : Array Nat := #[0xeb886, 0x153d5, 0x31922, 0x118bb, 0x778ee, 0xe975d, 0x10d12, 0x5f4e7, 0xc3b6a, 0x133e0, 0xf877d, 0x633b7, 0xea150, 0xb750a, 0x592d3, 0x488f9, 0xe270f, 0x57394, 0x9d856, 0x13af4, 0xa8828, 0xd3b4f, 0xbac79, 0xf62bf, 0x8d087, 0xc7ef3, 0xbf984, 0x3668a, 0x375cc, 0x7a86a, 0x2089c, 0x6b4e7, 0xe3c54, 0x1, 0x400]
def BandW10Read211858R (i : Fin 35) (j : Fin 2) : Nat := bandRead10_1858 BandW10Read211858RWords i.val j.val
def BandW10Read211858QWords : Array Nat := #[0xc0a0852, 0x74d04b6, 0x7be04ea, 0xa2c0798, 0xadb0487, 0x64c02f9, 0x77004fc, 0x817063a, 0xa790655, 0x8bc0656, 0x77b0573, 0x6e4049f, 0x9a80479, 0xa4b0770, 0xc7707a4, 0x79a0458, 0x9a2054e, 0x8f503eb, 0xaf50791, 0x83e0558, 0x84804f3, 0x84b06fb, 0x8b90594, 0x92a05aa, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def BandW10Read211858Q (i : Fin 35) (j : Fin 2) : Nat := bandRead16_1858 BandW10Read211858QWords i.val j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW10Read211858BWordRead : ∀ i : Fin 11,
    pack 67108864 (List.ofFn (BandW10Read211858B i)) = BandW10Read211858BWords[i.val]! := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW10Read211858Packed : ∀ i : Fin 35,
    (∑ t : Fin 11, BandW10Read211858A i t * BandW10Read211858BWords[t.val]!) =
      pack 67108864 (List.ofFn (BandW10Read211858R i)) + 1009 * pack 67108864 (List.ofFn (BandW10Read211858Q i)) := by
  decide +kernel

theorem BandW10Read211858Exact (i : Fin 35) (j : Fin 2) :
    (∑ t : Fin 11, (BandW10Read211858A i t : ZMod 1009) * (BandW10Read211858B t j : ZMod 1009)) = (BandW10Read211858R i j : ZMod 1009) :=
  band91_shared_product1858 (by decide : 11 ≤ 64) BandW10Read211858AWords BandW10Read211858BWords BandW10Read211858RWords BandW10Read211858QWords
    BandW10Read211858BWordRead BandW10Read211858Packed i j

#print axioms BandW10Read211858Exact
end RectangularH3.LowDeficit.BAND
