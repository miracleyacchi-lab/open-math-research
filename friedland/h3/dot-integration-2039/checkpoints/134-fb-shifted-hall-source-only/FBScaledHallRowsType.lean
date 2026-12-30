import FBScaledHallRows
open RectangularH3.DotFBWeighted
example {b:ℕ} (m d j:ℕ) (u v:Fin b→ℕ) (hit:finiteScaledHallTest m d j u v) :
    scaledBalancedHallTest m d j u v := finiteScaledHallTest_sound m d j u v hit
example (a n E j:ℕ) (hit:autoScaledHallRowsTest a n E j) :
    ScaledHallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) :=
  autoScaledHallRowsTest_sound a n E j hit
example (a n E j:ℕ) : Decidable (autoScaledHallRowsTest a n E j) := autoScaledHallRowsDecidable a n E j
example (a n E j:ℕ) (hit:autoScaledHallRowsCheck a n E j=true) :
    ScaledHallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) :=
  autoScaledHallRowsCheck_sound a n E j hit
#check @finiteScaledHallTest_sound
#check @autoScaledHallRowsTest_sound
#check @autoScaledHallRowsDecidable
#check @autoScaledHallRowsCheck_sound
#print axioms finiteScaledHallTest_sound
#print axioms autoScaledHallRowsTest_sound
#print axioms autoScaledHallRowsDecidable
#print axioms autoScaledHallRowsCheck_sound
