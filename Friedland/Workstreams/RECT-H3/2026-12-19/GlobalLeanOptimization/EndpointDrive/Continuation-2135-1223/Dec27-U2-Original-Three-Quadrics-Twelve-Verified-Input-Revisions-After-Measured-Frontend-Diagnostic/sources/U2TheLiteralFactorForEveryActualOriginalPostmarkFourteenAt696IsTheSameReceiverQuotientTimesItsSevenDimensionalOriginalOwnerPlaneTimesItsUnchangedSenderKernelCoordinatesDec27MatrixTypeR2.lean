import U2EveryNativeOriginalOwnerAtThe696MarksUsesItsOneImmutableSevenColumnPhysicalPlaneAndTheFourNativeSendersTheirOwnLastThreeFreeCoordinatesDec27CompactRowWordsR2
import U2TheOriginalThreeTrueFourBySeventyFourReceiverQuotientsAtThe696MarksSeeExactlyFourInitialPhysicalImagesWithOneSharedLastOwnerSlotNative63Dec27
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open Matrix
/-- Numbers 0,1,2 mean the three true matched senders at physical rows
1,3,5. The last sender stays at the literal row 6 and starts at owner 63. -/
def ownerOfOriginalFourteen696 (s:Fin 4)(i:Fin 11):Fin 74:=
 if h:s.val<3 then ⟨21*s.val+10+i.val,by have :=i.isLt;omega⟩
 else ⟨63+i.val,by have :=i.isLt;omega⟩
def genuinePhysicalPostmarkFourteenFlat696(s:Fin 4)(q:Fin 3):Matrix (Fin 11) (Fin 4×Fin 3) K:=
 fun i z=>((receiverFourQuotient696 q * ownerTruePlane696 (ownerOfOriginalFourteen696 s i)) *
     (fullSenderKernelThree696 s).submatrix
       (fun j:Fin 7=>(⟨7*i.val+j.val,by have :=i.isLt;have :=j.isLt;omega⟩:Fin 77)) id) z.1 z.2
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
