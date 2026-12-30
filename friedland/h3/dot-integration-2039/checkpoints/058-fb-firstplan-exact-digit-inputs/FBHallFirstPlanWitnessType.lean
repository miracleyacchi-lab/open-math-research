import FBHallFirstPlanWitness
open Finset RectangularH3.DotFBWeighted
example {a b j E:ℕ} {o:Fin b} {q p u v:Fin b→ℕ} (hit:HallRows a j E o q p u v) :
    ∃ U V:Fin b→Finset (Fin (a-(j+1))), RectangularH3.Upper.Move.V24Integer.firstPlan a b j o q p U V := exists_firstPlan_of_hall_rows hit
#check @exists_firstPlan_of_hall_rows
#print axioms exists_firstPlan_of_hall_rows
