import U2TheTruePhysicalEntireSharedReceiverQuotientIsAlwaysSpannedByTheComponentsOfEveryNonzeroActualSenderOnceItsOriginalFlatteningHasNoDecomposableKernelDec27PinnedStdBasisR2MatrixTypeR2
import U2TheActualOriginalSparse696MarkTableAllSevenOriginalGaleRowsAndTheThreeTrueRemainingReceiverLinesInTheFixedField1009Dec27ExactFinCastR2
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S6R0
open Matrix RectangularH3.Gale.OriginalPureTwoDec27
open scoped BigOperators
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
private def smallFRows:Array Nat:=#[0x89a6ed355b87a9f51681e6882316f3,0x3457a0345923a4268cbb3aa1c843ae,0xd01d5df30f2fd7fa07b5a9246d7266,0x94fb5449e4533eab00f90ad9ad84df,0x620d15708d66675a48cabe6f0f91df,0x36a71500a4285f9ca0ef980727147f,0xd8bade17cfcca79d43044b64fe50f9,0x1a236a8155c34ab70d730e5caed307,0x13e4ad69353fe5181155ccdd5bf1c4,0x7d312d2023180a5f0aac1a9cb0bbb6,0xaf3a416d704d6d4b6d9a81a1c7a9e8]
private def smallLRows:Array Nat:=#[0x664f10b3979ac457cb99afbd2,0xef918a06d6507cb02b637f6e4,0x2b7dbc35bad5bc7dff5b69936,0xe0fbc2acc7b6e90a9aa631959,0x63d4963320e80ad8f9c8b19bc,0xc81d84125acc021abf567b42c,0x8e9a47ce48770daa09719ad91,0x1252ba08117d47f321ceabeef,0x9c65b4eaef5eb42ef40176be6,0xbc33ff4a1eb24866d26328eab,0x0,0x0]
private def smallCRows:Array Nat:=#[0x125f,0xf58f6,0x7509f,0x7d25a,0xc82ce,0x970ce,0xcac3c,0x7feb0,0x1dc9d,0x34797,0x1,0x400]
private def smallHRows:Array Nat:=#[0x327db341,0x28350885,0x27a13346]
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
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S6R0
