import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17
open HeadCoreFactorPort

private theorem local_checked (b : Fin 6) :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=8) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5

private theorem cross_checked : ∀ b c : Fin 6, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=8) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3
  · exact cross4
  · exact cross5

theorem square : SquareWidthAnchors.BoundedSquare 11 17 :=
  HeadCoreFactorPort.bounded 11 17 6 5 8 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_17
