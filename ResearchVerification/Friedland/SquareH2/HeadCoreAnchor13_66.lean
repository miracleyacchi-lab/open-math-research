import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Local016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Local020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Local024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Local028
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Cross016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Cross020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Cross024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Cross028
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66
open HeadCoreFactorPort

private theorem local_checked (b : Fin 30) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=6) data b) (by decide)=true := by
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
  · exact local24
  · exact local25
  · exact local26
  · exact local27
  · exact local28
  · exact local29

private theorem cross_checked : ∀ b c : Fin 30, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=6) data b c)=true := by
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
  · exact cross24
  · exact cross25
  · exact cross26
  · exact cross27
  · exact cross28
  · exact cross29

theorem square : SquareWidthAnchors.BoundedSquare 13 66 :=
  HeadCoreFactorPort.bounded 13 66 30 6 6 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_66
