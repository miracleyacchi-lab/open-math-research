import FBConversionHallRows
open RectangularH3.DotFBWeighted
example (a n E j level:ℕ):conversionAmount a n E j level 0=0 := conversionAmount_zero a n E j level
example (a n E j level:ℕ):convertedU a n E j level 0=0 := convertedU_zero a n E j level
example (a n E j level:ℕ):convertedV a n E j level 0=0 := convertedV_zero a n E j level
example (a n E j level:ℕ) (hit:convertedHallRowsTest a n E j level) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (convertedU a n E j level) (convertedV a n E j level) :=
  convertedHallRowsTest_sound a n E j level hit
example (a n E j level:ℕ):Decidable (convertedHallRowsTest a n E j level) := convertedHallRowsDecidable a n E j level
example (a n E j level:ℕ) (hit:convertedHallRowsCheck a n E j level=true) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (convertedU a n E j level) (convertedV a n E j level) :=
  convertedHallRowsCheck_sound a n E j level hit
example (a n E j:ℕ) (hit:conversionHallRowsCheck a n E j=true) :
    ∃level:ℕ,HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (convertedU a n E j level) (convertedV a n E j level) :=
  conversionHallRowsCheck_sound a n E j hit
#check @conversionAmount_zero
#check @convertedU_zero
#check @convertedV_zero
#check @convertedHallRowsTest_sound
#check @convertedHallRowsDecidable
#check @convertedHallRowsCheck_sound
#check @conversionHallRowsCheck_sound
#print axioms conversionAmount_zero
#print axioms convertedU_zero
#print axioms convertedV_zero
#print axioms convertedHallRowsTest_sound
#print axioms convertedHallRowsDecidable
#print axioms convertedHallRowsCheck_sound
#print axioms conversionHallRowsCheck_sound
