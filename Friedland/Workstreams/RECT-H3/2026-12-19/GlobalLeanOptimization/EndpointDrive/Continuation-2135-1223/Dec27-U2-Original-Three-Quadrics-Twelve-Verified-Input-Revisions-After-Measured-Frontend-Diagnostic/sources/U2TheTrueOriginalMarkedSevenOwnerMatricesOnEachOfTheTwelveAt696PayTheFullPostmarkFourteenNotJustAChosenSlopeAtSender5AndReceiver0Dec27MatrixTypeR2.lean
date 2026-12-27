import U2TheTruePhysicalEntireSharedReceiverQuotientIsAlwaysSpannedByTheComponentsOfEveryNonzeroActualSenderOnceItsOriginalFlatteningHasNoDecomposableKernelDec27PinnedStdBasisR2MatrixTypeR2
import U2TheActualOriginalSparse696MarkTableAllSevenOriginalGaleRowsAndTheThreeTrueRemainingReceiverLinesInTheFixedField1009Dec27ExactFinCastR2
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S5R0
open Matrix RectangularH3.Gale.OriginalPureTwoDec27
open scoped BigOperators
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
private def smallFRows:Array Nat:=#[0xf9df17231fdfe35bfaf7f59a123aef,0xa09c53f960c6ef992ef01a79cc7526,0x96cdb979a6cb2af58e9af592107c64,0xedcd5deddaf23d388c2e1896d38585,0xbbbae61f7868369a1510906b008bcc,0xa44fe6b1ed9be420ad11922f87d597,0xbd317f8835c2d087a03197c6672fcc,0xb031e325dc5d19ba398caa91018521,0xbba3cbe06f8cea64cb4d864866e53b,0x2ad9e093081997274165ae2cb19c4f,0x14385070c9b8b812fa763317b315dd]
private def smallLRows:Array Nat:=#[0xa7984215c0aafe1888e8ba9da,0xb80e4f8bc843eaa237b8fe72,0x9ce7e24383bc42dc7ec99d547,0x354e6c2a6c19b10a185046216,0xf9d2d56758c4fc98132b86812,0x898ed33e4e5521ab18f281336,0x58ea3b8ceb2495ef595e0daab,0xf4bc87a20bd3840ca0b6697ef,0xbc2a8c9d44ca8f804d0d86028,0x84081718d5141ce5a17d8ad27,0x0,0x0]
private def smallCRows:Array Nat:=#[0x842e1,0x920f9,0x89fbc,0xd9f0e,0x51ae,0xda398,0xdd62b,0xb8cc3,0x34221,0x8ea31,0x1,0x400]
private def smallHRows:Array Nat:=#[0x1b1d5155,0x7ea6e54,0x37dc39f2]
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
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S5R0
