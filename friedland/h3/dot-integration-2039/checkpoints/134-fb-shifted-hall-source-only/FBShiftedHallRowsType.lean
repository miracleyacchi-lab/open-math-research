import FBShiftedHallRows
open RectangularH3.DotFBWeighted
example {b:ℕ} (m d j:ℕ) (u v:Fin b→ℕ) (hit:finiteShiftedHallTest m d j u v) :
    shiftedBalancedHallTest m d j u v := finiteShiftedHallTest_sound m d j u v hit
example {b:ℕ} (a n m d j:ℕ) (u v:Fin b→ℕ) (hit:paletteShiftedHallTest a n m d j u v) :
    shiftedBalancedHallTest m d j u v := paletteShiftedHallTest_sound a n m d j u v hit
example (a n E j:ℕ) (hit:autoShiftedHallRowsTest a n E j) :
    ShiftedHallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) :=
  autoShiftedHallRowsTest_sound a n E j hit
example (a n E j:ℕ) : Decidable (autoShiftedHallRowsTest a n E j) := autoShiftedHallRowsDecidable a n E j
example (a n E j:ℕ) (hit:autoShiftedHallRowsCheck a n E j=true) :
    ShiftedHallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) :=
  autoShiftedHallRowsCheck_sound a n E j hit
#check @finiteShiftedHallTest_sound
#check @paletteShiftedHallTest_sound
#check @autoShiftedHallRowsTest_sound
#check @autoShiftedHallRowsDecidable
#check @autoShiftedHallRowsCheck_sound
#print axioms finiteShiftedHallTest_sound
#print axioms paletteShiftedHallTest_sound
#print axioms autoShiftedHallRowsTest_sound
#print axioms autoShiftedHallRowsDecidable
#print axioms autoShiftedHallRowsCheck_sound
