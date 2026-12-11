import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19
open HeadCoreFactorPort

private theorem local_checked (b : Fin 6) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=18) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5

private theorem cross_checked : ∀ b c : Fin 6, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=18) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3
  · exact cross4
  · exact cross5

theorem square : SquareWidthAnchors.BoundedSquare 13 19 :=
  HeadCoreFactorPort.bounded 13 19 6 7 18 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_19
