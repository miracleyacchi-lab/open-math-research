import FAR98S4G00PackedV2SplitF_2039
open Matrix
open scoped BigOperators
open RectangularH3.FA2039S RectangularH3.FBOriginalV24
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
namespace RectangularH3.FA2039S.R98S4.G00
open RectangularH3.FA2039S.R98S4
example : ∀ (i:Fin 204), JBlockRow i<1024^25 := @JBlockReadBound
#print axioms JBlockReadBound
example : ∀ (i:Fin 204), qrPackFun 1024 25 (fun j=>radixDigit 1024 (JT i) (jIndex j))=JBlockRow i := @JBlockReadCheck
#print axioms JBlockReadCheck
example (i:Fin 204)(j:Fin 25) : radixDigit 1024 (JBlockRow i) j=radixDigit 1024 (JT i) (jIndex j) := @JBlockRead i j
#print axioms JBlockRead
example : ∀ (i:Fin 204), JPD i<268435456^25 := @JPDBound
#print axioms JPDBound
example : ∀ (i:Fin 204), packedRowDot 1024 6 (MixRow i) (SlicePC (HPoint i))=JPD i := @JDot
#print axioms JDot
example : ∀ (i:Fin 204), residueSpread2039 268435456 1024 1009 25 (JPD i)=JBlockRow i := @JResidue
#print axioms JResidue
example (h:Fin 204)(j:Fin 25) :
   (∑ k:Fin 6,(radixDigit 1024 (MixRow h) k:ZMod 1009)*
     (radixDigit 1024 (SliceRow (HPoint h) k) j:ZMod 1009)) =
     (radixDigit 1024 (JBlockRow h) j:ZMod 1009) := @JBlockProduct h j
#print axioms JBlockProduct
end RectangularH3.FA2039S.R98S4.G00
