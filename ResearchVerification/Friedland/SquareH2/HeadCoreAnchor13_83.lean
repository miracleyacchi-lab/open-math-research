import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Local016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Local020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Local024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Local028
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Local032
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Local036
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Cross016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Cross020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Cross024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Cross028
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Cross032
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Cross036
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83
open HeadCoreFactorPort

private theorem local_checked (b : Fin 38) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=7) (k:=12) data b) (by decide)=true := by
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
  · exact local30
  · exact local31
  · exact local32
  · exact local33
  · exact local34
  · exact local35
  · exact local36
  · exact local37

private theorem cross_checked : ∀ b c : Fin 38, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=7) (k:=12) data b c)=true := by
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
  · exact cross30
  · exact cross31
  · exact cross32
  · exact cross33
  · exact cross34
  · exact cross35
  · exact cross36
  · exact cross37

theorem square : SquareWidthAnchors.BoundedSquare 13 83 :=
  HeadCoreFactorPort.bounded 13 83 38 7 12 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_83
