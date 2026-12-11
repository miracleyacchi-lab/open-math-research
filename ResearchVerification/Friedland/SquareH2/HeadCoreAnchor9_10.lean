import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_10Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_10Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_10Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_10Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_10
open HeadCoreFactorPort

private theorem local_checked (b : Fin 3) :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=7) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2

private theorem cross_checked : ∀ b c : Fin 3, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=7) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2

theorem square : SquareWidthAnchors.BoundedSquare 9 10 :=
  HeadCoreFactorPort.bounded 9 10 3 4 7 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_10
