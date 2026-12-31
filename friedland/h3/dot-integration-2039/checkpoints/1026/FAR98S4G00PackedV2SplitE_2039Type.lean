import FAR98S4G00PackedV2SplitE_2039
open Matrix
open scoped BigOperators
open RectangularH3.FA2039S RectangularH3.FBOriginalV24
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
namespace RectangularH3.FA2039S.R98S4.G00
open RectangularH3.FA2039S.R98S4
example : ∀ (i:Fin 98) (k:Fin 6), SliceRow i k<1024^25 := @SliceBound
#print axioms SliceBound
example : ∀ (i:Fin 98) (k:Fin 6), qrPackFun 1024 25 (fun j=>radixDigit 1024 (ContractRow (ContractFlat (j,k))) i)=SliceRow i k := @SliceCheck
#print axioms SliceCheck
example (t:Fin 98)(k:Fin 6)(j:Fin 25) :
 radixDigit 1024 (SliceRow t k) j=radixDigit 1024 (ContractRow (ContractFlat (j,k))) t := @SliceRead t k j
#print axioms SliceRead
example : ∀ (i:Fin 98) (k:Fin 6), spreadDigits 1024 268435456 25 (SliceRow i k)=SlicePC i k := @SliceSpread
#print axioms SliceSpread
example : ∀ (i:Fin 98) (k:Fin 6), SlicePC i k<268435456^25 := @SlicePCBound
#print axioms SlicePCBound
end RectangularH3.FA2039S.R98S4.G00
