import Lift
import AnchorTable
import Cut4335
import Cut4400
import Cut4536
import Cut4693
import Cut5200
import Cut5290
import Cut5508
import Cut5600

namespace ResearchVerification.Friedland.SquareH2.Additional
open SquareWidthAnchors _root_.Friedland.Binary

theorem rank4335 : BoundedSquare 15 17 := by
  apply LiftTwo.of_kernel 15 17 Cut4335.P (by decide) (by decide)
  exact Wide.selected_kernel 15 17 17 93 Cut4335.P 78 Cut4335.tail 60 Cut4335.sel 61 Cut4335.ops (by decide) Cut4335.check
#print axioms rank4335

theorem rank4400 : BoundedSquare 11 20 := by
  apply LiftTwo.of_kernel 11 20 Cut4400.P (by decide) (by decide)
  exact Wide.selected_kernel 11 20 20 90 Cut4400.P 79 Cut4400.tail 62 Cut4400.sel 63 Cut4400.ops (by decide) Cut4400.check
#print axioms rank4400

theorem rank4536 : BoundedSquare 14 18 := by
  apply LiftTwo.of_kernel 14 18 Cut4536.P (by decide) (by decide)
  exact Wide.selected_kernel 14 18 18 95 Cut4536.P 81 Cut4536.tail 62 Cut4536.sel 63 Cut4536.ops (by decide) Cut4536.check
#print axioms rank4536

theorem rank4693 : BoundedSquare 13 19 := by
  apply LiftTwo.of_kernel 13 19 Cut4693.P (by decide) (by decide)
  exact Wide.selected_kernel 13 19 19 96 Cut4693.P 83 Cut4693.tail 63 Cut4693.sel 65 Cut4693.ops (by decide) Cut4693.check
#print axioms rank4693

theorem rank5200 : BoundedSquare 13 20 := by
  apply LiftTwo.of_kernel 13 20 Cut5200.P (by decide) (by decide)
  exact Wide.selected_kernel 13 20 20 102 Cut5200.P 89 Cut5200.tail 67 Cut5200.sel 68 Cut5200.ops (by decide) Cut5200.check
#print axioms rank5200

theorem rank5290 : BoundedSquare 10 23 := by
  apply LiftTwo.of_kernel 10 23 Cut5290.P (by decide) (by decide)
  exact Wide.selected_kernel 10 23 23 98 Cut5290.P 88 Cut5290.tail 68 Cut5290.sel 70 Cut5290.ops (by decide) Cut5290.check
#print axioms rank5290

theorem rank5508 : BoundedSquare 17 18 := by
  apply LiftTwo.of_kernel 17 18 Cut5508.P (by decide) (by decide)
  exact Wide.selected_kernel 17 18 18 108 Cut5508.P 91 Cut5508.tail 68 Cut5508.sel 69 Cut5508.ops (by decide) Cut5508.check
#print axioms rank5508

theorem rank5600 : BoundedSquare 14 20 := by
  apply LiftTwo.of_kernel 14 20 Cut5600.P (by decide) (by decide)
  exact Wide.selected_kernel 14 20 20 108 Cut5600.P 94 Cut5600.tail 69 Cut5600.sel 71 Cut5600.ops (by decide) Cut5600.check
#print axioms rank5600

theorem remaining_iff :
    (∀ i, BoundedSquare (Fixed74.pair i).1 (Fixed74.pair i).2) ↔
      ∀ j, BoundedSquare (nextPair j).1 (nextPair j).2 :=
  drop BoundedSquare rank5508 rank4335 rank4536 rank5600 rank5290 rank5200 rank4400 rank4693
#print axioms remaining_iff
end ResearchVerification.Friedland.SquareH2.Additional
