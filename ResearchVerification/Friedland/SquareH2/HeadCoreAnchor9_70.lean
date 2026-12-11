import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Local016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Local020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Local024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Local028
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Local032
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Cross016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Cross020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Cross024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Cross028
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Cross032
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
open HeadCoreFactorPort

private theorem local_checked (b : Fin 33) :
    HeadCorePackedCheck.localOK (localMatrix (a:=9) (h:=4) (k:=3) data b) (by decide)=true := by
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

private theorem cross_checked : ∀ b c : Fin 33, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=9) (h:=4) (k:=3) data b c)=true := by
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

theorem square : SquareWidthAnchors.BoundedSquare 9 70 :=
  HeadCoreFactorPort.bounded 9 70 33 4 3 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor9_70
