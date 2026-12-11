import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33
open HeadCoreFactorPort

private theorem local_checked (b : Fin 13) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=15) data b) (by decide)=true := by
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

private theorem cross_checked : ∀ b c : Fin 13, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=15) data b c)=true := by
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

theorem square : SquareWidthAnchors.BoundedSquare 13 33 :=
  HeadCoreFactorPort.bounded 13 33 13 7 15 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_33
