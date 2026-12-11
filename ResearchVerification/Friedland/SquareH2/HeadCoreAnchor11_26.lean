import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26
open HeadCoreFactorPort

private theorem local_checked (b : Fin 10) :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=12) data b) (by decide)=true := by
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
  · exact local9

private theorem cross_checked : ∀ b c : Fin 10, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=12) data b c)=true := by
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
  · exact cross9

theorem square : SquareWidthAnchors.BoundedSquare 11 26 :=
  HeadCoreFactorPort.bounded 11 26 10 6 12 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_26
