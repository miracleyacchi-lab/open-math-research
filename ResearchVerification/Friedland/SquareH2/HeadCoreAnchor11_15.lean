import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15
open HeadCoreFactorPort

private theorem local_checked (b : Fin 5) :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=9) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4

private theorem cross_checked : ∀ b c : Fin 5, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=9) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3
  · exact cross4

theorem square : SquareWidthAnchors.BoundedSquare 11 15 :=
  HeadCoreFactorPort.bounded 11 15 5 5 9 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_15
