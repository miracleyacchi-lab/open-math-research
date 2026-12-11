import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Local016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Cross016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
open HeadCoreFactorPort

private theorem local_checked (b : Fin 18) :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=5) (k:=8) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5
  · exact local6
  · exact local7
  · exact local8
  · exact local9
  · exact local10
  · exact local11
  · exact local12
  · exact local13
  · exact local14
  · exact local15
  · exact local16
  · exact local17

private theorem cross_checked : ∀ b c : Fin 18, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=5) (k:=8) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3
  · exact cross4
  · exact cross5
  · exact cross6
  · exact cross7
  · exact cross8
  · exact cross9
  · exact cross10
  · exact cross11
  · exact cross12
  · exact cross13
  · exact cross14
  · exact cross15
  · exact cross16
  · exact cross17

theorem square : SquareWidthAnchors.BoundedSquare 9 41 :=
  HeadCoreFactorPort.bounded 9 41 18 5 8 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_41
