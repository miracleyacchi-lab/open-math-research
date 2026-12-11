import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_14Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_14Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_14Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_14Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_14
open HeadCoreFactorPort

private theorem local_checked (b : Fin 4) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=14) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3

private theorem cross_checked : ∀ b c : Fin 4, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=14) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3

theorem square : SquareWidthAnchors.BoundedSquare 13 14 :=
  HeadCoreFactorPort.bounded 13 14 4 6 14 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_14
