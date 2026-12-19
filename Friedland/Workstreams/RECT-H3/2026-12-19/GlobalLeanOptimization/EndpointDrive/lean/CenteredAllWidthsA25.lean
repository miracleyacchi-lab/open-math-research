import CenteredWidthCover
import CenteredGroupA25B045N04
import CenteredGroupA25B049N04
import CenteredGroupA25B053N04
import CenteredGroupA25B057N04
import CenteredGroupA25B061N04
import CenteredGroupA25B065N04
import CenteredGroupA25B069N04
import CenteredGroupA25B073N03
import CenteredGroupA25B078N04
import CenteredGroupA25B082N04
import CenteredGroupA25B086N04
import CenteredGroupA25B090N04
import CenteredGroupA25B094N02
import CenteredGroupA25B096N02
import CenteredGroupA25B098N01
import CenteredPairedAdjacentWidth
import CenteredPairedWidthBatch00
import CenteredPairedWidthBatch01
import CenteredProductionA25B025
import CenteredProductionA25B027
import CenteredProductionA25B029
import CenteredProductionA25B031
import CenteredProductionA25B033
import CenteredProductionA25B035
import CenteredProductionA25B037
import CenteredProductionA25B039
import CenteredProductionA25B041
import CenteredProductionA25B043

namespace RectangularH3.Centered.ResidueGridAudit
def closedRow25 : List (MassBlock 25) := [
  MassBlock.ofOld range_25_25_ok,
  MassBlock.ofOld range_25_27_ok,
  MassBlock.ofOld range_25_29_ok,
  MassBlock.ofOld range_25_31_ok,
  MassBlock.ofOld range_25_33_ok,
  MassBlock.ofOld range_25_35_ok,
  MassBlock.ofOld range_25_37_ok,
  MassBlock.ofOld range_25_39_ok,
  MassBlock.ofOld range_25_41_ok,
  MassBlock.ofOld range_25_43_ok,
  MassBlock.ofNew group_25_45_4_ok,
  MassBlock.ofNew group_25_49_4_ok,
  MassBlock.ofNew group_25_53_4_ok,
  MassBlock.ofNew group_25_57_4_ok,
  MassBlock.ofNew group_25_61_4_ok,
  MassBlock.ofNew group_25_65_4_ok,
  MassBlock.ofNew group_25_69_4_ok,
  MassBlock.ofNew group_25_73_3_ok,
  MassBlock.ofOldWidth ok_25_76,
  MassBlock.ofOldWidth width25_77_ok,
  MassBlock.ofNew group_25_78_4_ok,
  MassBlock.ofNew group_25_82_4_ok,
  MassBlock.ofNew group_25_86_4_ok,
  MassBlock.ofNew group_25_90_4_ok,
  MassBlock.ofNew group_25_94_2_ok,
  MassBlock.ofNew group_25_96_2_ok,
  MassBlock.ofNew group_25_98_1_ok,
  MassBlock.ofOldWidth ok_25_99]
theorem closedRow25_check : massRowCovered 25 closedRow25=true := by decide +kernel
theorem closedWidthMass25 (b : Nat) (hl : 25≤b) (hh : b<4*25) : WidthMass 25 b :=
  widthMass_of_coveredRow 25 b closedRow25 closedRow25_check hl hh
#print axioms closedWidthMass25
end RectangularH3.Centered.ResidueGridAudit
