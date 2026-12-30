import FBHeadHallRows
open RectangularH3.DotFBWeighted
example (a n E j d:ℕ) (hit:headHallRowsTest a n E j d) :
    HallRows a j E (0:Fin (n+1)) (headQ n E j d) (autoP n j)
      (headU a n E j d) (headV a n E j d) :=
  headHallRowsTest_sound a n E j d hit
example (a n E j d:ℕ) : Decidable (headHallRowsTest a n E j d) := headHallRowsDecidable a n E j d
example (a n E j d:ℕ) (hit:headHallRowsCheck a n E j d=true) :
    HallRows a j E (0:Fin (n+1)) (headQ n E j d) (autoP n j)
      (headU a n E j d) (headV a n E j d) :=
  headHallRowsCheck_sound a n E j d hit
example (a n E j:ℕ) (hit:anyHeadHallRowsCheck a n E j=true) :
    ∃d:ℕ, HallRows a j E (0:Fin (n+1)) (headQ n E j d) (autoP n j)
      (headU a n E j d) (headV a n E j d) :=
  anyHeadHallRowsCheck_sound a n E j hit
#check @headHallRowsTest_sound
#check @headHallRowsDecidable
#check @headHallRowsCheck_sound
#check @anyHeadHallRowsCheck_sound
#print axioms headHallRowsTest_sound
#print axioms headHallRowsDecidable
#print axioms headHallRowsCheck_sound
#print axioms anyHeadHallRowsCheck_sound
