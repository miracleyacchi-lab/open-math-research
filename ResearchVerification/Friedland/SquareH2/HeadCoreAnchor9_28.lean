import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28
open HeadCoreFactorPort

private theorem local_checked (b : Fin 12) :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=4) data b) (by decide)=true := by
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

private theorem cross_checked : ∀ b c : Fin 12, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=4) data b c)=true := by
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

theorem square : SquareWidthAnchors.BoundedSquare 9 28 :=
  HeadCoreFactorPort.bounded 9 28 12 4 4 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_28
