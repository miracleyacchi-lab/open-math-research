import CenteredWidthCover
import CenteredGroupA29B029N04
import CenteredGroupA29B033N04
import CenteredGroupA29B037N04
import CenteredGroupA29B041N04
import CenteredGroupA29B045N04
import CenteredGroupA29B049N04
import CenteredGroupA29B053N04
import CenteredGroupA29B057N04
import CenteredGroupA29B061N04
import CenteredGroupA29B065N04
import CenteredGroupA29B069N04
import CenteredGroupA29B073N04
import CenteredGroupA29B077N04
import CenteredGroupA29B081N04
import CenteredGroupA29B085N04
import CenteredGroupA29B089N04
import CenteredGroupA29B093N04
import CenteredGroupA29B097N04
import CenteredGroupA29B101N02
import CenteredGroupA29B103N02
import CenteredGroupA29B105N04
import CenteredGroupA29B109N02
import CenteredGroupA29B111N02
import CenteredGroupA29B113N03

namespace RectangularH3.Centered.ResidueGridAudit
def closedRow29 : List (MassBlock 29) := [
  MassBlock.ofNew group_29_29_4_ok,
  MassBlock.ofNew group_29_33_4_ok,
  MassBlock.ofNew group_29_37_4_ok,
  MassBlock.ofNew group_29_41_4_ok,
  MassBlock.ofNew group_29_45_4_ok,
  MassBlock.ofNew group_29_49_4_ok,
  MassBlock.ofNew group_29_53_4_ok,
  MassBlock.ofNew group_29_57_4_ok,
  MassBlock.ofNew group_29_61_4_ok,
  MassBlock.ofNew group_29_65_4_ok,
  MassBlock.ofNew group_29_69_4_ok,
  MassBlock.ofNew group_29_73_4_ok,
  MassBlock.ofNew group_29_77_4_ok,
  MassBlock.ofNew group_29_81_4_ok,
  MassBlock.ofNew group_29_85_4_ok,
  MassBlock.ofNew group_29_89_4_ok,
  MassBlock.ofNew group_29_93_4_ok,
  MassBlock.ofNew group_29_97_4_ok,
  MassBlock.ofNew group_29_101_2_ok,
  MassBlock.ofNew group_29_103_2_ok,
  MassBlock.ofNew group_29_105_4_ok,
  MassBlock.ofNew group_29_109_2_ok,
  MassBlock.ofNew group_29_111_2_ok,
  MassBlock.ofNew group_29_113_3_ok]
theorem closedRow29_check : massRowCovered 29 closedRow29=true := by decide +kernel
theorem closedWidthMass29 (b : Nat) (hl : 29≤b) (hh : b<4*29) : WidthMass 29 b :=
  widthMass_of_coveredRow 29 b closedRow29 closedRow29_check hl hh
#print axioms closedWidthMass29
end RectangularH3.Centered.ResidueGridAudit
