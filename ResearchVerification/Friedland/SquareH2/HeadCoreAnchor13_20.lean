import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20
open HeadCoreFactorPort

private theorem local_checked (b : Fin 7) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=11) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5
  · exact local6

private theorem cross_checked : ∀ b c : Fin 7, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=11) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3
  · exact cross4
  · exact cross5
  · exact cross6

theorem square : SquareWidthAnchors.BoundedSquare 13 20 :=
  HeadCoreFactorPort.bounded 13 20 7 6 11 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_20
