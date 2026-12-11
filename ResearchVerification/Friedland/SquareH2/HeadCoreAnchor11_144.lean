import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Input
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local028
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local032
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local036
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local040
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local044
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local048
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local052
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local056
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local060
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local064
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Local068
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross000
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross004
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross008
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross012
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross016
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross020
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross024
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross028
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross032
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross036
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross040
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross044
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross048
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross052
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross056
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross060
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross064
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Cross068
import ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144Stack

namespace ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
open HeadCoreFactorPort

private theorem local_checked (b : Fin 69) :
    HeadCorePackedCheck.localOK (localMatrix (a:=11) (h:=6) (k:=9) data b) (by decide)=true := by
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
  · exact local51
  · exact local52
  · exact local53
  · exact local54
  · exact local55
  · exact local56
  · exact local57
  · exact local58
  · exact local59
  · exact local60
  · exact local61
  · exact local62
  · exact local63
  · exact local64
  · exact local65
  · exact local66
  · exact local67
  · exact local68

private theorem cross_checked : ∀ b c : Fin 69, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=11) (h:=6) (k:=9) data b c)=true := by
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
  · exact cross51
  · exact cross52
  · exact cross53
  · exact cross54
  · exact cross55
  · exact cross56
  · exact cross57
  · exact cross58
  · exact cross59
  · exact cross60
  · exact cross61
  · exact cross62
  · exact cross63
  · exact cross64
  · exact cross65
  · exact cross66
  · exact cross67
  · exact cross68

theorem square : SquareWidthAnchors.BoundedSquare 11 144 :=
  HeadCoreFactorPort.bounded 11 144 69 6 9 data (by decide) (by decide)
    (by decide) (by decide) local_checked stack_checked cross_checked

#print axioms square
end ResearchVerification.Friedland.SquareH2.HeadCoreAnchor11_144
