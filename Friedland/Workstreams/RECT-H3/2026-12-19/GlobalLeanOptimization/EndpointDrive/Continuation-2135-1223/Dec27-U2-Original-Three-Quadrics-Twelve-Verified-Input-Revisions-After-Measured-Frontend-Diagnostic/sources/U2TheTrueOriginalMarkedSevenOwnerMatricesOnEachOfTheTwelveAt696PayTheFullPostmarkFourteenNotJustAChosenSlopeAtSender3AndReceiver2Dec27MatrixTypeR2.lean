import U2TheTruePhysicalEntireSharedReceiverQuotientIsAlwaysSpannedByTheComponentsOfEveryNonzeroActualSenderOnceItsOriginalFlatteningHasNoDecomposableKernelDec27PinnedStdBasisR2MatrixTypeR2
import U2TheActualOriginalSparse696MarkTableAllSevenOriginalGaleRowsAndTheThreeTrueRemainingReceiverLinesInTheFixedField1009Dec27ExactFinCastR2
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S3R2
open Matrix RectangularH3.Gale.OriginalPureTwoDec27
open scoped BigOperators
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
private def smallFRows:Array Nat:=#[0xf31080755401df246d34f66e9d0ea8,0x85011f732b1e11f272ee19c372a7dd,0x787015551112ff018e1d6ba76f3f16,0xe44b9177ece23317cf6f5cae2c2198,0x424216a35d94e3ab2717c1220cf3da,0x6946becd95c74a7d463af3ca4188d0,0x3ebc9cdfe62e633c0a51e3512b92f7,0x457ec47332dfa9dbda3221f63269da,0x8849ce39d16dc2a6d6108eaa286688,0x900e818adb1854441171739c33310a,0xcd92c1b165e9064374a355f90b8b57]
private def smallLRows:Array Nat:=#[0xe20d1957cb92594f168bd07d6,0x4c26e0032faa5b74cb163bd7b,0xe79320466d7605746c391e7b9,0x68f6cf4bce32635db7b56afa4,0x813a5d1e78b42a486613455df,0x4e6e18d8d6dfe3367c47e3677,0x78f10560fc6e064249aae7683,0x26406841d48dc1c28b337327,0xb065f0cf148f590ded8f68c1e,0xb7ea0a24eb97427d3adcf2b82,0x0,0x0]
private def smallCRows:Array Nat:=#[0xa73d8,0x8211d,0xabb65,0xa5b09,0x14ac8,0x91b6,0xbf4e9,0x6276,0xb54c,0x6638e,0x1,0x400]
private def smallHRows:Array Nat:=#[0x302728a4,0xd97e126,0xa2b3fae]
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
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S3R2
