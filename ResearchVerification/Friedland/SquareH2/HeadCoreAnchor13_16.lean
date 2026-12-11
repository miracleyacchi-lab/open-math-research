import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16
open HeadCoreFactorPort

private theorem local_checked (b : Fin 5) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=13) data b) (by decide)=true := by
  fin_cases b
  · exact local0
  · exact local1
  · exact local2
  · exact local3
  · exact local4

private theorem cross_checked : ∀ b c : Fin 5, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=13) data b c)=true := by
  intro b
  fin_cases b
  · exact cross0
  · exact cross1
  · exact cross2
  · exact cross3
  · exact cross4

theorem square : SquareWidthAnchors.BoundedSquare 13 16 :=
  HeadCoreFactorPort.bounded 13 16 5 6 13 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_16
