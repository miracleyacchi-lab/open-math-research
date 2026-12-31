import FAR98S4G00PackedV2SplitD_2039
open Matrix
open scoped BigOperators
open RectangularH3.FA2039S RectangularH3.FBOriginalV24
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
namespace RectangularH3.FA2039S.R98S4.G00
open RectangularH3.FA2039S.R98S4
example : ∀ (i:Fin 204), MixRow i<1024^6 := @MixReadBound
#print axioms MixReadBound
example : ∀ (i:Fin 204), qrPackFun 1024 6 (fun j=>mixNat i j)=MixRow i := @MixReadCheck
#print axioms MixReadCheck
example (i:Fin 204)(j:Fin 6) : radixDigit 1024 (MixRow i) j=mixNat i j := @MixRead i j
#print axioms MixRead
end RectangularH3.FA2039S.R98S4.G00
