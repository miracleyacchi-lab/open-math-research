import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_15Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_15Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_15Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_15Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_15
open HeadCoreFactorPort

private theorem local_checked (b : Fin 4) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=20) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3

private theorem cross_checked : ∀ b c : Fin 4, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=20) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3

theorem square : SquareWidthAnchors.BoundedSquare 13 15 :=
  HeadCoreFactorPort.bounded 13 15 4 7 20 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_15
