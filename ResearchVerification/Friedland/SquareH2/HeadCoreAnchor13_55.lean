import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Local016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Local020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Cross016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Cross020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
open HeadCoreFactorPort

private theorem local_checked (b : Fin 24) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=13) data b) (by decide)=true := by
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
  · exact local21
  · exact local22
  · exact local23

private theorem cross_checked : ∀ b c : Fin 24, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=13) data b c)=true := by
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
  · exact cross21
  · exact cross22
  · exact cross23

theorem square : SquareWidthAnchors.BoundedSquare 13 55 :=
  HeadCoreFactorPort.bounded 13 55 24 7 13 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_55
