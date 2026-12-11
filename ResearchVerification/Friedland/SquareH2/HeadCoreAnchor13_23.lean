import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23
open HeadCoreFactorPort

private theorem local_checked (b : Fin 8) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=17) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5
  · exact local6
  · exact local7

private theorem cross_checked : ∀ b c : Fin 8, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=17) data b c)=true := by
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

theorem square : SquareWidthAnchors.BoundedSquare 13 23 :=
  HeadCoreFactorPort.bounded 13 23 8 7 17 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_23
