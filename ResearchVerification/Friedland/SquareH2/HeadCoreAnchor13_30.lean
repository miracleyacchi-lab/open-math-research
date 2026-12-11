import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30
open HeadCoreFactorPort

private theorem local_checked (b : Fin 12) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=9) data b) (by decide)=true := by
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
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=9) data b c)=true := by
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

theorem square : SquareWidthAnchors.BoundedSquare 13 30 :=
  HeadCoreFactorPort.bounded 13 30 12 6 9 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_30
