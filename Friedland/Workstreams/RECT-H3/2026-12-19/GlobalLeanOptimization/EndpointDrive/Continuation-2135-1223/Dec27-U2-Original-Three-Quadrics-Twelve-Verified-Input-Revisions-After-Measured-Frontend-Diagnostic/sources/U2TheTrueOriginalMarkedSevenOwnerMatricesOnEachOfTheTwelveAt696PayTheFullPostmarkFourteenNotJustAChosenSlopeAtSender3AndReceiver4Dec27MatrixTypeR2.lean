import U2TheTruePhysicalEntireSharedReceiverQuotientIsAlwaysSpannedByTheComponentsOfEveryNonzeroActualSenderOnceItsOriginalFlatteningHasNoDecomposableKernelDec27PinnedStdBasisR2MatrixTypeR2
import U2TheActualOriginalSparse696MarkTableAllSevenOriginalGaleRowsAndTheThreeTrueRemainingReceiverLinesInTheFixedField1009Dec27ExactFinCastR2
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S3R4
open Matrix RectangularH3.Gale.OriginalPureTwoDec27
open scoped BigOperators
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
private def smallFRows:Array Nat:=#[0xd0150e082d07f5cde309d0861c1063,0x5581571ddccefee7f37c6b62083c2b,0x986b06caaf70c5155f484b76555d8a,0x9e07aa6ba95d244c9969724ae5ea6d,0x84344b3bbfed52e24f6c7370b6e94d,0xf752c865a8a02dc612edf73eab3338,0x724642ce228ca5a60b67ed8b1d4208,0x45ba30f07e34174769d0f270321017,0x85591d098224e2812b997b274d628d,0x64529f01faeb45ebddc60313a518e9,0x714044e7c2e7b6944363286bbb2925]
private def smallLRows:Array Nat:=#[0xd2f61a2fd22f9f8b97c6a1bcc,0xf6f7edb093e3f6bcdd682a28a,0xf6cf0873c28eb7400180a7aa0,0x4c9f069e6f33389a8336e211,0xd5b4fc7a50a8d5b086e5e4dca,0xb3f20b8af0abb17bcad6f48bb,0x4f2801d71ad4c0db8e24e3449,0x7c2353b4c94f643f58f1a7a2,0xbaf06bdacedb6049ae7de51cb,0xf225f1c11a2dd2d17e399d67d,0x0,0x0]
private def smallCRows:Array Nat:=#[0x1c00c,0x8a37,0x31c20,0x8e14,0x43c10,0x3d30f,0x99bbf,0xb9e0f,0x6da3b,0xc803c,0x1,0x400]
private def smallHRows:Array Nat:=#[0x26cc97f0,0x1d0cda00,0x287cc280]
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
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S3R4
