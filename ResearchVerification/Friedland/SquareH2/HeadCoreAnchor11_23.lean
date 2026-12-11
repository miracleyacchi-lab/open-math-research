import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23
open HeadCoreFactorPort

private theorem local_checked (b : Fin 9) :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=7) data b) (by decide)=true := by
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
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=7) data b c)=true := by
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

theorem square : SquareWidthAnchors.BoundedSquare 11 23 :=
  HeadCoreFactorPort.bounded 11 23 9 5 7 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_23
