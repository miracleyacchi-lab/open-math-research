import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18
open HeadCoreFactorPort

private theorem local_checked (b : Fin 7) :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=5) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4
  · exact local5
  · exact local6

private theorem cross_checked : ∀ b c : Fin 7, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=5) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3
  · exact cross4
  · exact cross5
  · exact cross6

theorem square : SquareWidthAnchors.BoundedSquare 9 18 :=
  HeadCoreFactorPort.bounded 9 18 7 4 5 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_18
