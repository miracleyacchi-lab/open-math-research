import FAR98S4G00PackedV2SplitB_2039
open Matrix
open scoped BigOperators
open RectangularH3.FA2039S RectangularH3.FBOriginalV24
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
namespace RectangularH3.FA2039S.R98S4.G00
open RectangularH3.FA2039S.R98S4
example (j:Fin 6×Fin 18) : (OuterFlat j).val=j.1.val*18+j.2.val := @OuterFlatRead j
#print axioms OuterFlatRead
example : ∀ (i:Fin 83), OY i<1024^6 := @OYReadBound
#print axioms OYReadBound
example : ∀ (i:Fin 83), qrPackFun 1024 6 (fun j=>pynat (Outside i) j)=OY i := @OYReadCheck
#print axioms OYReadCheck
example (i:Fin 83)(j:Fin 6) : radixDigit 1024 (OY i) j=pynat (Outside i) j := @OYRead i j
#print axioms OYRead
example : ∀ (i:Fin 83), OZ i<1024^18 := @OZReadBound
#print axioms OZReadBound
example : ∀ (i:Fin 83), qrPackFun 1024 18 (fun j=>pznat (Outside i) j)=OZ i := @OZReadCheck
#print axioms OZReadCheck
example (i:Fin 83)(j:Fin 18) : radixDigit 1024 (OZ i) j=pznat (Outside i) j := @OZRead i j
#print axioms OZRead
example : ∀ (i:Fin 83), spreadDigits 1024 (268435456^18) 6 (OY i)*spreadDigits 1024 268435456 18 (OZ i)=spreadDigits 1024 268435456 108 (ORow i)+1009*spreadDigits 1024 268435456 108 (OrdinaryOuterQ i) := @OrdinaryOuterCheck
#print axioms OrdinaryOuterCheck
example (i:Fin 83)(j:Fin 108) :
 (radixDigit 1024 (OY i) (OuterFlat.symm j).1*radixDigit 1024 (OZ i) (OuterFlat.symm j).2)%1009 =
   (radixDigit 1024 (ORow i) j)%1009 := @OrdinaryOuterRead i j
#print axioms OrdinaryOuterRead
example : ∀ (i:Fin 108), UTRow i<1024^25 := @UTReadBound
#print axioms UTReadBound
example : ∀ (i:Fin 108), qrPackFun 1024 25 (fun j=>radixDigit 1024 (URow j) i)=UTRow i := @UTReadCheck
#print axioms UTReadCheck
example (i:Fin 108)(j:Fin 25) : radixDigit 1024 (UTRow i) j=radixDigit 1024 (URow j) i := @UTRead i j
#print axioms UTRead
example : ∀ (i:Fin 108), spreadDigits 1024 268435456 25 (UTRow i)=OAnnPC i := @OAnnSpread
#print axioms OAnnSpread
example : ∀ (i:Fin 108), OAnnPC i<268435456^25 := @OAnnPCBound
#print axioms OAnnPCBound
example : ∀ (i:Fin 83), OAnnPD i<268435456^25 := @OAnnPDBound
#print axioms OAnnPDBound
example : ∀ (i:Fin 83), packedRowDot 1024 108 (ORow i) OAnnPC=OAnnPD i := @OAnnDot
#print axioms OAnnDot
example : ∀ (i:Fin 83), OZero i<1024^25 := @OAnnRBound
#print axioms OAnnRBound
example : ∀ (i:Fin 83), residueSpread2039 268435456 1024 1009 25 (OAnnPD i)=OZero i := @OAnnResidue
#print axioms OAnnResidue
example : s4LowMat (n := @OAnnProduct
#print axioms OAnnProduct
example : ∀ (i:Fin 25) (j:Fin 25), radixDigit 1024 (URow i) (freeO j)=(if i=j then 1 else 0) := @UFreeRead
#print axioms UFreeRead
example : ∀ (i:Fin 83), OSelT i<1024^83 := @OSelTReadBound
#print axioms OSelTReadBound
example : ∀ (i:Fin 83), qrPackFun 1024 83 (fun j=>radixDigit 1024 (ORow i) (pivO j))=OSelT i := @OSelTReadCheck
#print axioms OSelTReadCheck
example (i:Fin 83)(j:Fin 83) : radixDigit 1024 (OSelT i) j=radixDigit 1024 (ORow i) (pivO j) := @OSelTRead i j
#print axioms OSelTRead
example : ∀ (i:Fin 83), OPivotInvTPC i=spreadDigits 1024 268435456 83 (OSelT i) := @OPivotInvTCSpread
#print axioms OPivotInvTCSpread
example : ∀ (i:Fin 83), OPivotInvTPQ i=spreadDigits 262144 268435456 83 (OPivotInvTQRow i) := @OPivotInvTQSpread
#print axioms OPivotInvTQSpread
example : ∀ (i:Fin 83), packedRowDot 1024 83 (OInvT i) OPivotInvTPC=1009*OPivotInvTPQ i+268435456^(i).val := @OPivotInvTDot
#print axioms OPivotInvTDot
example : s4LowMat (n := @OPivotInvTProduct
#print axioms OPivotInvTProduct
end RectangularH3.FA2039S.R98S4.G00
