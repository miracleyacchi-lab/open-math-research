import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Local016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Local020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Cross016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Cross020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
open HeadCoreFactorPort

private theorem local_checked (b : Fin 21) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=7) data b) (by decide)=true := by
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
  · exact local15
  · exact local16
  · exact local17
  · exact local18
  · exact local19
  · exact local20

private theorem cross_checked : ∀ b c : Fin 21, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=7) data b c)=true := by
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
  · exact cross15
  · exact cross16
  · exact cross17
  · exact cross18
  · exact cross19
  · exact cross20

theorem square : SquareWidthAnchors.BoundedSquare 13 48 :=
  HeadCoreFactorPort.bounded 13 48 21 6 7 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_48
