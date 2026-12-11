import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local028
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local032
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local036
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local040
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local044
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Local048
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross028
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross032
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross036
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross040
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross044
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Cross048
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
open HeadCoreFactorPort

private theorem local_checked (b : Fin 51) :
    HeadCorePackedCheck.localOK (localMatrix (a:=13) (h:=6) (k:=5) data b) (by decide)=true := by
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
  · exact local38
  · exact local39
  · exact local40
  · exact local41
  · exact local42
  · exact local43
  · exact local44
  · exact local45
  · exact local46
  · exact local47
  · exact local48
  · exact local49
  · exact local50

private theorem cross_checked : ∀ b c : Fin 51, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=5) data b c)=true := by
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
  · exact cross38
  · exact cross39
  · exact cross40
  · exact cross41
  · exact cross42
  · exact cross43
  · exact cross44
  · exact cross45
  · exact cross46
  · exact cross47
  · exact cross48
  · exact cross49
  · exact cross50

theorem square : SquareWidthAnchors.BoundedSquare 13 108 :=
  HeadCoreFactorPort.bounded 13 108 51 6 5 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor13_108
