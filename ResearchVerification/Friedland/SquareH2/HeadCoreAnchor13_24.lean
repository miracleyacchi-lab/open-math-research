import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24
open HeadCoreFactorPort

private theorem local_checked (b : Fin 9) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=10) data b) (by decide)=true := by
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

private theorem cross_checked : ∀ b c : Fin 9, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=10) data b c)=true := by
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

theorem square : SquareWidthAnchors.BoundedSquare 13 24 :=
  HeadCoreFactorPort.bounded 13 24 9 6 10 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_24
