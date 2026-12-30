import FBHallActualMiniPlan
open RectangularH3.DotFBWeighted
example {a b j E:ℕ} {o:Fin b} {q p u v:Fin b→ℕ} (hit:HallRows a j E o q p u v) : RectangularH3.Upper.Move.Plan a b j q := RectangularH3.Upper.Move.V24Integer.plan_of_hall_rows hit
#check @RectangularH3.Upper.Move.V24Integer.plan_of_hall_rows
#print axioms RectangularH3.Upper.Move.V24Integer.plan_of_hall_rows
