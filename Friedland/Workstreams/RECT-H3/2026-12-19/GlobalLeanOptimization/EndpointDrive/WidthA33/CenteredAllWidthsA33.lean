import CenteredWidthCover
import CenteredGroupA33B033N04
import CenteredGroupA33B037N04
import CenteredGroupA33B041N04
import CenteredGroupA33B045N04
import CenteredGroupA33B049N04
import CenteredGroupA33B053N04
import CenteredGroupA33B057N04
import CenteredGroupA33B061N04
import CenteredGroupA33B065N04
import CenteredGroupA33B069N04
import CenteredGroupA33B073N04
import CenteredGroupA33B077N04
import CenteredGroupA33B081N04
import CenteredGroupA33B085N04
import CenteredGroupA33B089N04
import CenteredGroupA33B093N04
import CenteredGroupA33B097N04
import CenteredGroupA33B101N04
import CenteredGroupA33B105N04
import CenteredGroupA33B109N04
import CenteredGroupA33B113N04
import CenteredGroupA33B117N04
import CenteredGroupA33B121N02
import CenteredGroupA33B123N02
import CenteredGroupA33B125N02
import CenteredGroupA33B127N02
import CenteredGroupA33B129N03

namespace RectangularH3.Centered.ResidueGridAudit
def closedRow33 : List (MassBlock 33) := [
  MassBlock.ofNew group_33_33_4_ok,
  MassBlock.ofNew group_33_37_4_ok,
  MassBlock.ofNew group_33_41_4_ok,
  MassBlock.ofNew group_33_45_4_ok,
  MassBlock.ofNew group_33_49_4_ok,
  MassBlock.ofNew group_33_53_4_ok,
  MassBlock.ofNew group_33_57_4_ok,
  MassBlock.ofNew group_33_61_4_ok,
  MassBlock.ofNew group_33_65_4_ok,
  MassBlock.ofNew group_33_69_4_ok,
  MassBlock.ofNew group_33_73_4_ok,
  MassBlock.ofNew group_33_77_4_ok,
  MassBlock.ofNew group_33_81_4_ok,
  MassBlock.ofNew group_33_85_4_ok,
  MassBlock.ofNew group_33_89_4_ok,
  MassBlock.ofNew group_33_93_4_ok,
  MassBlock.ofNew group_33_97_4_ok,
  MassBlock.ofNew group_33_101_4_ok,
  MassBlock.ofNew group_33_105_4_ok,
  MassBlock.ofNew group_33_109_4_ok,
  MassBlock.ofNew group_33_113_4_ok,
  MassBlock.ofNew group_33_117_4_ok,
  MassBlock.ofNew group_33_121_2_ok,
  MassBlock.ofNew group_33_123_2_ok,
  MassBlock.ofNew group_33_125_2_ok,
  MassBlock.ofNew group_33_127_2_ok,
  MassBlock.ofNew group_33_129_3_ok]
theorem closedRow33_check : massRowCovered 33 closedRow33=true := by decide +kernel
theorem closedWidthMass33 (b : Nat) (hl : 33≤b) (hh : b<4*33) : WidthMass 33 b :=
  widthMass_of_coveredRow 33 b closedRow33 closedRow33_check hl hh
#print axioms closedWidthMass33
end RectangularH3.Centered.ResidueGridAudit
