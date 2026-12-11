import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_13Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_13Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_13Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_13Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_13
open HeadCoreFactorPort

private theorem local_checked (b : Fin 3) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=21) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2

private theorem cross_checked : ∀ b c : Fin 3, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=21) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2

theorem square : SquareWidthAnchors.BoundedSquare 13 13 :=
  HeadCoreFactorPort.bounded 13 13 3 7 21 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_13
