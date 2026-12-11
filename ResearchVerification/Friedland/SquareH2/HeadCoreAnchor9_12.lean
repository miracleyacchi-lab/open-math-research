import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_12Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_12Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_12Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_12Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_12
open HeadCoreFactorPort

private theorem local_checked (b : Fin 4) :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=6) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3

private theorem cross_checked : ∀ b c : Fin 4, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=6) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3

theorem square : SquareWidthAnchors.BoundedSquare 9 12 :=
  HeadCoreFactorPort.bounded 9 12 4 4 6 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_12
