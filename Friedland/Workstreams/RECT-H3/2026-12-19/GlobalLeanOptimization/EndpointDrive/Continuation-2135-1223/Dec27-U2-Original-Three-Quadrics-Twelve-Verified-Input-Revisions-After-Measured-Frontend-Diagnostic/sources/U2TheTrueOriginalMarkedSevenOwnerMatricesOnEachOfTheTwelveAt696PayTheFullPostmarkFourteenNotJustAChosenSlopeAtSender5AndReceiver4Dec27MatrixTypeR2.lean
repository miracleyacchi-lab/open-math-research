import U2TheTruePhysicalEntireSharedReceiverQuotientIsAlwaysSpannedByTheComponentsOfEveryNonzeroActualSenderOnceItsOriginalFlatteningHasNoDecomposableKernelDec27PinnedStdBasisR2MatrixTypeR2
import U2TheActualOriginalSparse696MarkTableAllSevenOriginalGaleRowsAndTheThreeTrueRemainingReceiverLinesInTheFixedField1009Dec27ExactFinCastR2
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S5R4
open Matrix RectangularH3.Gale.OriginalPureTwoDec27
open scoped BigOperators
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
private def smallFRows:Array Nat:=#[0xad614dcadfefe004634429de991bca,0xe19faa82db19a6b0c34de58d8d13b7,0x9ca5758f403241cd3690118bda161a,0xdd8f112127170a2f4145f8df9e936a,0x9d4534a0f6b398538f00e62ddf1a27,0x6c3eb60cf98393024ce29b5553e7da,0xb591c3e9c37eb8046c01d15df916d3,0x1decc1dc3279368e52b9d5f91e2170,0x9c5a7113b8201b2cf12fc3a6af3d7b,0x70b223b0b2fa414791039aa6ff3b71,0xf3f61aed465232902c81463b46b353]
private def smallLRows:Array Nat:=#[0x5d0530eca6a19c280f2850432,0xb3370dbad4b09fcd595cb0ab4,0x229b6b32fe194ae87e5057fe6,0x31cae1f7b126d46a152a88615,0x87234069c19a6e3ad6141b85f,0xea51865039c0a4fa3620956bc,0x1a10a48e3d9c6228aed83f36a,0xc6638cd906575b79637f7e09c,0x811f573df49d9063a38bbd68,0x9859033a9ed580fe826e73205,0x0,0x0]
private def smallCRows:Array Nat:=#[0x5a2e3,0xeac4e,0x82ba8,0xa4be9,0xa731b,0x8a6bf,0xb5393,0x1e758,0xb3217,0x2e094,0x1,0x400]
private def smallHRows:Array Nat:=#[0x24acc038,0x283c7a61,0x2e394718]
private def dig (q:Array Nat) (i j:Nat):K:=((q[i]!.shiftRight (10*j)%1024:ℕ):K)
def actualFlat:Matrix (Fin 11) (Fin 4×Fin 3) K:=fun i j=>dig smallFRows i.val (3*j.1.val+j.2.val)
private def leftCoord:Matrix (Fin 4×Fin 3) (Fin 11) K:=fun j i=>dig smallLRows (3*j.1.val+j.2.val) i.val
private def u: (Fin 4×Fin 3)→K := fun j=>dig smallCRows (3*j.1.val+j.2.val) 0
private def v: (Fin 4×Fin 3)→K := fun j=>dig smallCRows (3*j.1.val+j.2.val) 1
private def f:Fin 4×Fin 3:=(3,1)
private def g:Fin 4×Fin 3:=(3,2)
private def a:Fin 3→Fin 4:=![0,0,0]
private def b:Fin 3→Fin 4:=![1,1,1]
private def c:Fin 3→Fin 3:=![0,0,1]
private def e:Fin 3→Fin 3:=![1,2,2]
private def Y:Matrix (Fin 3) (Fin 3) K:=fun i j=>dig smallHRows i.val j.val
private def tri:Matrix (Fin 3) (Fin 3) K:=fun k=>![
 u (a k,c k)*u (b k,e k)-u (a k,e k)*u (b k,c k),
 u (a k,c k)*v (b k,e k)+v (a k,c k)*u (b k,e k)-u (a k,e k)*v (b k,c k)-v (a k,e k)*u (b k,c k),
 v (a k,c k)*v (b k,e k)-v (a k,e k)*v (b k,c k)]
/-- This check certifies the given small numerical flattening over F1009,
not its still separately verified identification with the three original
matrix factors Q, owner seven-plane, and sender kernel coordinates. -/
theorem every_original_sender_direction_has_four_dimensional_range_on_this_specified_eleven_block_table :
 ∀z:Fin 3→K,z≠0→Submodule.span K (Set.range (fun i:Fin 11=>fun t:Fin 4=>∑b':Fin 3,actualFlat i (t,b')*z b'))=⊤:=by
 apply (all_marked_original_sender_components_span_the_whole_shared_receiver_iff_the_physical_flattening_kills_no_nonzero_decomposable_pair actualFlat).mpr
 have red:∀i j,ZMod.val ((leftCoord*actualFlat) i j + (if j=f then u i else 0) + (if j=g then v i else 0))=ZMod.val (if i=j then (1:K) else 0):=by decide +kernel
 have q:∀i j,ZMod.val ((Y*tri) i j)=ZMod.val ((1:Matrix (Fin 3) (Fin 3) K) i j):=by decide +kernel
 apply no_original_pure_nonzero_pair_of_full_three_quadrics_on_the_whole_true_two_coordinate_kernel actualFlat leftCoord u v f g
   (fun i j=>ZMod.val_injective 1009 (red i j)) a b c e Y
 exact Matrix.ext fun i j=>ZMod.val_injective 1009 (q i j)
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S5R4
