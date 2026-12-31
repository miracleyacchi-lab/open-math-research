import FAR98S4G00PackedV2SplitC_2039
open Matrix
open scoped BigOperators
open RectangularH3.FA2039S RectangularH3.FBOriginalV24
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
namespace RectangularH3.FA2039S.R98S4.G00
open RectangularH3.FA2039S.R98S4
example (j:Fin 25×Fin 6) : (ContractFlat j).val=j.1.val*6+j.2.val := @ContractFlatRead j
#print axioms ContractFlatRead
example : ∀ (i:Fin 150), UFlatRow i<1024^18 := @UFlatReadBound
#print axioms UFlatReadBound
example : ∀ (i:Fin 150), qrPackFun 1024 18 (fun j=>radixDigit 1024 (URow (ContractFlat.symm i).1) (OuterFlat ((ContractFlat.symm i).2,j)))=UFlatRow i := @UFlatReadCheck
#print axioms UFlatReadCheck
example (i:Fin 150)(j:Fin 18) : radixDigit 1024 (UFlatRow i) j=radixDigit 1024 (URow (ContractFlat.symm i).1) (OuterFlat ((ContractFlat.symm i).2,j)) := @UFlatRead i j
#print axioms UFlatRead
example : ∀ (i:Fin 18), spreadDigits 1024 268435456 98 (PZT i)=ContractPC i := @ContractSpread
#print axioms ContractSpread
example : ∀ (i:Fin 18), ContractPC i<268435456^98 := @ContractPCBound
#print axioms ContractPCBound
example : ∀ (i:Fin 150), ContractPD i<268435456^98 := @ContractPDBound
#print axioms ContractPDBound
example : ∀ (i:Fin 150), packedRowDot 1024 18 (UFlatRow i) ContractPC=ContractPD i := @ContractDot
#print axioms ContractDot
example : ∀ (i:Fin 150), ContractRow i<1024^98 := @ContractRBound
#print axioms ContractRBound
example : ∀ (i:Fin 150), residueSpread2039 268435456 1024 1009 98 (ContractPD i)=ContractRow i := @ContractResidue
#print axioms ContractResidue
example : s4LowMat (n := @ContractProduct
#print axioms ContractProduct
end RectangularH3.FA2039S.R98S4.G00
