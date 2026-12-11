import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Local016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Local020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Local024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Cross016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Cross020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Cross024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
open HeadCoreFactorPort

private theorem local_checked (b : Fin 27) :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=10) data b) (by decide)=true := by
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

private theorem cross_checked : ∀ b c : Fin 27, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=10) data b c)=true := by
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

theorem square : SquareWidthAnchors.BoundedSquare 11 60 :=
  HeadCoreFactorPort.bounded 11 60 27 6 10 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_60
