import FAR98S4G00PackedV4SplitA_2039
open Matrix
open scoped BigOperators
open RectangularH3.FA2039S RectangularH3.FBOriginalV24
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
namespace RectangularH3.FA2039S.R98S4.G00
open RectangularH3.FA2039S.R98S4
example : ∀ (i:Fin 6), ProjectYPD i<268435456^98 := @ProjectYPDBound
#print axioms ProjectYPDBound
example : ∀ (i:Fin 6), packedRowDot 1024 13 (PRow i) CommonYPC=ProjectYPD i := @ProjectYDot
#print axioms ProjectYDot
example : ∀ (i:Fin 6), PYT i<1024^98 := @ProjectYRBound
#print axioms ProjectYRBound
example : ∀ (i:Fin 6), residueSpread2039 268435456 1024 1009 98 (ProjectYPD i)=PYT i := @ProjectYResidue
#print axioms ProjectYResidue
example : s4LowMat (n:=13) PRow * s4LowMat (n:=98) YT = s4LowMat (n:=98) PYT := @ProjectYProduct
#print axioms ProjectYProduct
example : ∀ (i:Fin 18), ProjectZPD i<268435456^98 := @ProjectZPDBound
#print axioms ProjectZPDBound
example : ∀ (i:Fin 18), packedRowDot 1024 33 (QRow i) CommonZPC=ProjectZPD i := @ProjectZDot
#print axioms ProjectZDot
example : ∀ (i:Fin 18), PZT i<1024^98 := @ProjectZRBound
#print axioms ProjectZRBound
example : ∀ (i:Fin 18), residueSpread2039 268435456 1024 1009 98 (ProjectZPD i)=PZT i := @ProjectZResidue
#print axioms ProjectZResidue
example : s4LowMat (n:=33) QRow * s4LowMat (n:=98) ZT = s4LowMat (n:=98) PZT := @ProjectZProduct
#print axioms ProjectZProduct
example : Function.Injective pivY := @pivYInj
#print axioms pivYInj
example : Function.Injective freeY := @freeYInj
#print axioms freeYInj
example : ∀ j:Fin 13,(∃ u,pivY u=j)∨∃ w,freeY w=j := @coverY
#print axioms coverY
example : Function.Injective pivZ := @pivZInj
#print axioms pivZInj
example : Function.Injective freeZ := @freeZInj
#print axioms freeZInj
example : ∀ j:Fin 33,(∃ u,pivZ u=j)∨∃ w,freeZ w=j := @coverZ
#print axioms coverZ
example : Function.Injective pivF := @pivFInj
#print axioms pivFInj
example : Function.Injective freeF := @freeFInj
#print axioms freeFInj
example : ∀ j:Fin 8,(∃ u,pivF u=j)∨∃ w,freeF w=j := @coverF
#print axioms coverF
example : Function.Injective pivO := @pivOInj
#print axioms pivOInj
example : Function.Injective freeO := @freeOInj
#print axioms freeOInj
example : ∀ j:Fin 108,(∃ u,pivO u=j)∨∃ w,freeO w=j := @coverO
#print axioms coverO
example : ∀ (i:Fin 6) (j:Fin 7), pynat (YLabels j) i=0 := @YAnnRead
#print axioms YAnnRead
example : ∀ (i:Fin 18) (j:Fin 15), pznat (ZLabels j) i=0 := @ZAnnRead
#print axioms ZAnnRead
example : ∀ (i:Fin 6) (j:Fin 6), radixDigit 1024 (PRow i) (freeY j)=(if i=j then 1 else 0) := @PFreeRead
#print axioms PFreeRead
example : ∀ (i:Fin 18) (j:Fin 18), radixDigit 1024 (QRow i) (freeZ j)=(if i=j then 1 else 0) := @QFreeRead
#print axioms QFreeRead
example : ∀ (i:Fin 7), YSel i<1024^7 := @YSelReadBound
#print axioms YSelReadBound
example : ∀ (i:Fin 7), qrPackFun 1024 7 (fun j=>ynat (YLabels j) (pivY i))=YSel i := @YSelReadCheck
#print axioms YSelReadCheck
example (i:Fin 7)(j:Fin 7) : radixDigit 1024 (YSel i) j=ynat (YLabels j) (pivY i) := @YSelRead i j
#print axioms YSelRead
example : ∀ (i:Fin 7), YPivotPC i=spreadDigits 1024 268435456 7 (YInv i) := @YPivotCSpread
#print axioms YPivotCSpread
example : ∀ (i:Fin 7), YPivotPQ i=spreadDigits 262144 268435456 7 (YPivotQRow i) := @YPivotQSpread
#print axioms YPivotQSpread
example : ∀ (i:Fin 7), packedRowDot 1024 7 (YSel i) YPivotPC=1009*YPivotPQ i+268435456^(i).val := @YPivotDot
#print axioms YPivotDot
example : s4LowMat (n:=7) YSel * s4LowMat (n:=7) YInv=1 := @YPivotProduct
#print axioms YPivotProduct
example : ∀ (i:Fin 15), ZSel i<1024^15 := @ZSelReadBound
#print axioms ZSelReadBound
example : ∀ (i:Fin 15), qrPackFun 1024 15 (fun j=>znat (ZLabels j) (pivZ i))=ZSel i := @ZSelReadCheck
#print axioms ZSelReadCheck
example (i:Fin 15)(j:Fin 15) : radixDigit 1024 (ZSel i) j=znat (ZLabels j) (pivZ i) := @ZSelRead i j
#print axioms ZSelRead
example : ∀ (i:Fin 15), ZPivotPC i=spreadDigits 1024 268435456 15 (ZInv i) := @ZPivotCSpread
#print axioms ZPivotCSpread
example : ∀ (i:Fin 15), ZPivotPQ i=spreadDigits 262144 268435456 15 (ZPivotQRow i) := @ZPivotQSpread
#print axioms ZPivotQSpread
example : ∀ (i:Fin 15), packedRowDot 1024 15 (ZSel i) ZPivotPC=1009*ZPivotPQ i+268435456^(i).val := @ZPivotDot
#print axioms ZPivotDot
example : s4LowMat (n:=15) ZSel * s4LowMat (n:=15) ZInv=1 := @ZPivotProduct
#print axioms ZPivotProduct
example : ∀ (i:Fin 6), FRow i<1024^8 := @FReadBound
#print axioms FReadBound
example : ∀ (i:Fin 6), qrPackFun 1024 8 (fun j=>pynat (FLabels j) i)=FRow i := @FReadCheck
#print axioms FReadCheck
example (i:Fin 6)(j:Fin 8) : radixDigit 1024 (FRow i) j=pynat (FLabels j) i := @FRead i j
#print axioms FRead
example : ∀ (i:Fin 6), FSel i<1024^6 := @FSelReadBound
#print axioms FSelReadBound
example : ∀ (i:Fin 6), qrPackFun 1024 6 (fun j=>radixDigit 1024 (FRow i) (pivF j))=FSel i := @FSelReadCheck
#print axioms FSelReadCheck
example (i:Fin 6)(j:Fin 6) : radixDigit 1024 (FSel i) j=radixDigit 1024 (FRow i) (pivF j) := @FSelRead i j
#print axioms FSelRead
example : ∀ (i:Fin 6), FPivotPC i=spreadDigits 1024 268435456 6 (FInv i) := @FPivotCSpread
#print axioms FPivotCSpread
example : ∀ (i:Fin 6), FPivotPQ i=spreadDigits 262144 268435456 6 (FPivotQRow i) := @FPivotQSpread
#print axioms FPivotQSpread
example : ∀ (i:Fin 6), packedRowDot 1024 6 (FSel i) FPivotPC=1009*FPivotPQ i+268435456^(i).val := @FPivotDot
#print axioms FPivotDot
example : s4LowMat (n:=6) FSel * s4LowMat (n:=6) FInv=1 := @FPivotProduct
#print axioms FPivotProduct
example : ∀ (i:Fin 8), WColRow i<1024^2 := @WReadBound
#print axioms WReadBound
example : ∀ (i:Fin 8), qrPackFun 1024 2 (fun j=>radixDigit 1024 (WAll (12:Fin 13) (⟨(j).val,by omega⟩:Fin 3)) i)=WColRow i := @WReadCheck
#print axioms WReadCheck
example (i:Fin 8)(j:Fin 2) : radixDigit 1024 (WColRow i) j=radixDigit 1024 (WAll (12:Fin 13) (⟨(j).val,by omega⟩:Fin 3)) i := @WRead i j
#print axioms WRead
example : ∀ (i:Fin 8), spreadDigits 1024 268435456 2 (WColRow i)=WAnnPC i := @WAnnSpread
#print axioms WAnnSpread
example : ∀ (i:Fin 8), WAnnPC i<268435456^2 := @WAnnPCBound
#print axioms WAnnPCBound
example : ∀ (i:Fin 6), WAnnPD i<268435456^2 := @WAnnPDBound
#print axioms WAnnPDBound
example : ∀ (i:Fin 6), packedRowDot 1024 8 (FRow i) WAnnPC=WAnnPD i := @WAnnDot
#print axioms WAnnDot
example : ∀ (i:Fin 6), WZero i<1024^2 := @WAnnRBound
#print axioms WAnnRBound
example : ∀ (i:Fin 6), residueSpread2039 268435456 1024 1009 2 (WAnnPD i)=WZero i := @WAnnResidue
#print axioms WAnnResidue
example : s4LowMat (n:=8) FRow * s4LowMat (n:=2) WColRow = s4LowMat (n:=2) WZero := @WAnnProduct
#print axioms WAnnProduct
example : ∀ (i:Fin 2) (j:Fin 2), radixDigit 1024 (WColRow (freeF i)) j=(if i=j then 1 else 0) := @WFreeRead
#print axioms WFreeRead
example : ∀ (i:Fin 13), CombinedSel i<1024^13 := @CombinedSelReadBound
#print axioms CombinedSelReadBound
example : ∀ (i:Fin 13), qrPackFun 1024 13 (fun j=>ynat (CombinedPivot j) i)=CombinedSel i := @CombinedSelReadCheck
#print axioms CombinedSelReadCheck
example (i:Fin 13)(j:Fin 13) : radixDigit 1024 (CombinedSel i) j=ynat (CombinedPivot j) i := @CombinedSelRead i j
#print axioms CombinedSelRead
example : ∀ (i:Fin 13), CombinedPivotInversePC i=spreadDigits 1024 268435456 13 (CombinedInv i) := @CombinedPivotInverseCSpread
#print axioms CombinedPivotInverseCSpread
example : ∀ (i:Fin 13), CombinedPivotInversePQ i=spreadDigits 262144 268435456 13 (CombinedPivotInverseQRow i) := @CombinedPivotInverseQSpread
#print axioms CombinedPivotInverseQSpread
example : ∀ (i:Fin 13), packedRowDot 1024 13 (CombinedSel i) CombinedPivotInversePC=1009*CombinedPivotInversePQ i+268435456^(i).val := @CombinedPivotInverseDot
#print axioms CombinedPivotInverseDot
example : s4LowMat (n:=13) CombinedSel * s4LowMat (n:=13) CombinedInv=1 := @CombinedPivotInverseProduct
#print axioms CombinedPivotInverseProduct
end RectangularH3.FA2039S.R98S4.G00
