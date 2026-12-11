import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31
open HeadCoreFactorPort

private theorem local_checked (b : Fin 13) :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=5) (k:=6) data b) (by decide)=true := by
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
  · exact local10
  · exact local11
  · exact local12

private theorem cross_checked : ∀ b c : Fin 13, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=5) (k:=6) data b c)=true := by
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
  · exact cross10
  · exact cross11
  · exact cross12

theorem square : SquareWidthAnchors.BoundedSquare 11 31 :=
  HeadCoreFactorPort.bounded 11 31 13 5 6 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_31
