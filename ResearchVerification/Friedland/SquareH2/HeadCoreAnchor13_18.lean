import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18
open HeadCoreFactorPort

private theorem local_checked (b : Fin 6) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=12) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5

private theorem cross_checked : ∀ b c : Fin 6, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=12) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3
  · exact cross4
  · exact cross5

theorem square : SquareWidthAnchors.BoundedSquare 13 18 :=
  HeadCoreFactorPort.bounded 13 18 6 6 12 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_18
