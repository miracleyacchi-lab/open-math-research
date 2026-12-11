import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17
open HeadCoreFactorPort

private theorem local_checked (b : Fin 5) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=19) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4

private theorem cross_checked : ∀ b c : Fin 5, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=19) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3
  · exact cross4

theorem square : SquareWidthAnchors.BoundedSquare 13 17 :=
  HeadCoreFactorPort.bounded 13 17 5 7 19 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_17
