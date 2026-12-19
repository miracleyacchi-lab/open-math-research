import CenteredWidthCover
import CenteredGroupA30B030N04
import CenteredGroupA30B034N04
import CenteredGroupA30B038N04
import CenteredGroupA30B042N04
import CenteredGroupA30B046N04
import CenteredGroupA30B050N04
import CenteredGroupA30B054N04
import CenteredGroupA30B058N04
import CenteredGroupA30B062N04
import CenteredGroupA30B066N04
import CenteredGroupA30B070N04
import CenteredGroupA30B074N04
import CenteredGroupA30B078N04
import CenteredGroupA30B082N04
import CenteredGroupA30B086N04
import CenteredGroupA30B090N04
import CenteredGroupA30B094N04
import CenteredGroupA30B098N04
import CenteredGroupA30B102N04
import CenteredGroupA30B106N02
import CenteredGroupA30B108N02
import CenteredGroupA30B110N02
import CenteredGroupA30B112N02
import CenteredGroupA30B114N02
import CenteredGroupA30B116N02
import CenteredGroupA30B118N02

namespace RectangularH3.Centered.ResidueGridAudit
def closedRow30 : List (MassBlock 30) := [
  MassBlock.ofNew group_30_30_4_ok,
  MassBlock.ofNew group_30_34_4_ok,
  MassBlock.ofNew group_30_38_4_ok,
  MassBlock.ofNew group_30_42_4_ok,
  MassBlock.ofNew group_30_46_4_ok,
  MassBlock.ofNew group_30_50_4_ok,
  MassBlock.ofNew group_30_54_4_ok,
  MassBlock.ofNew group_30_58_4_ok,
  MassBlock.ofNew group_30_62_4_ok,
  MassBlock.ofNew group_30_66_4_ok,
  MassBlock.ofNew group_30_70_4_ok,
  MassBlock.ofNew group_30_74_4_ok,
  MassBlock.ofNew group_30_78_4_ok,
  MassBlock.ofNew group_30_82_4_ok,
  MassBlock.ofNew group_30_86_4_ok,
  MassBlock.ofNew group_30_90_4_ok,
  MassBlock.ofNew group_30_94_4_ok,
  MassBlock.ofNew group_30_98_4_ok,
  MassBlock.ofNew group_30_102_4_ok,
  MassBlock.ofNew group_30_106_2_ok,
  MassBlock.ofNew group_30_108_2_ok,
  MassBlock.ofNew group_30_110_2_ok,
  MassBlock.ofNew group_30_112_2_ok,
  MassBlock.ofNew group_30_114_2_ok,
  MassBlock.ofNew group_30_116_2_ok,
  MassBlock.ofNew group_30_118_2_ok]
theorem closedRow30_check : massRowCovered 30 closedRow30=true := by decide +kernel
theorem closedWidthMass30 (b : Nat) (hl : 30≤b) (hh : b<4*30) : WidthMass 30 b :=
  widthMass_of_coveredRow 30 b closedRow30 closedRow30_check hl hh
#print axioms closedWidthMass30
end RectangularH3.Centered.ResidueGridAudit
