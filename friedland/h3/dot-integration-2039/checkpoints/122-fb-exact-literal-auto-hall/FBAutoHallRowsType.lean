import FBAutoHallRows
open scoped BigOperators
open RectangularH3.DotFBWeighted
example {I:Type*} [Fintype I] (m d j:ℕ) (u v:I→ℕ) :
    finiteBalancedHallTest m d j u v ↔ balancedHallTest m d j u v := finiteBalancedHallTest_iff m d j u v
example (a n E j:ℕ) (hit:autoHallRowsTest a n E j) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := autoHallRowsTest_sound a n E j hit
example (a n E j:ℕ) (hit:autoHallRowsCheck a n E j=true) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := autoHallRowsCheck_sound a n E j hit
#check @finiteBalancedHallTest_iff
#check @autoHallRowsTest_sound
example (a n E j:ℕ) : Decidable (autoHallRowsTest a n E j) := autoHallRowsDecidable a n E j
#check @autoHallRowsDecidable
#check @autoHallRowsCheck_sound
#print axioms finiteBalancedHallTest_iff
#print axioms autoHallRowsTest_sound
#print axioms autoHallRowsDecidable
#print axioms autoHallRowsCheck_sound
