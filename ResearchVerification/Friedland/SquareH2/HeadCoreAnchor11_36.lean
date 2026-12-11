import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36
open HeadCoreFactorPort

private theorem local_checked (b : Fin 15) :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=11) data b) (by decide)=true := by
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
  · exact local13
  · exact local14

private theorem cross_checked : ∀ b c : Fin 15, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=11) data b c)=true := by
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
  · exact cross13
  · exact cross14

theorem square : SquareWidthAnchors.BoundedSquare 11 36 :=
  HeadCoreFactorPort.bounded 11 36 15 6 11 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_36
