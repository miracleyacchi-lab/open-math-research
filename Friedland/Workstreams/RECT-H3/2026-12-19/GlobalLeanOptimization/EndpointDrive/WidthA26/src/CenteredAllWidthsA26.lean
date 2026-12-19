import CenteredWidthCover
import CenteredGroupA26B026N04
import CenteredGroupA26B030N04
import CenteredGroupA26B034N04
import CenteredGroupA26B038N04
import CenteredGroupA26B042N04
import CenteredGroupA26B046N04
import CenteredGroupA26B050N04
import CenteredGroupA26B054N04
import CenteredGroupA26B058N04
import CenteredGroupA26B062N04
import CenteredGroupA26B066N04
import CenteredGroupA26B070N04
import CenteredGroupA26B074N04
import CenteredGroupA26B078N04
import CenteredGroupA26B082N04
import CenteredGroupA26B086N04
import CenteredGroupA26B090N04
import CenteredGroupA26B094N04
import CenteredGroupA26B098N04
import CenteredGroupA26B102N02

namespace RectangularH3.Centered.ResidueGridAudit
def closedRow26 : List (MassBlock 26) := [
  MassBlock.ofNew group_26_26_4_ok,
  MassBlock.ofNew group_26_30_4_ok,
  MassBlock.ofNew group_26_34_4_ok,
  MassBlock.ofNew group_26_38_4_ok,
  MassBlock.ofNew group_26_42_4_ok,
  MassBlock.ofNew group_26_46_4_ok,
  MassBlock.ofNew group_26_50_4_ok,
  MassBlock.ofNew group_26_54_4_ok,
  MassBlock.ofNew group_26_58_4_ok,
  MassBlock.ofNew group_26_62_4_ok,
  MassBlock.ofNew group_26_66_4_ok,
  MassBlock.ofNew group_26_70_4_ok,
  MassBlock.ofNew group_26_74_4_ok,
  MassBlock.ofNew group_26_78_4_ok,
  MassBlock.ofNew group_26_82_4_ok,
  MassBlock.ofNew group_26_86_4_ok,
  MassBlock.ofNew group_26_90_4_ok,
  MassBlock.ofNew group_26_94_4_ok,
  MassBlock.ofNew group_26_98_4_ok,
  MassBlock.ofNew group_26_102_2_ok]
theorem closedRow26_check : massRowCovered 26 closedRow26=true := by decide +kernel
theorem closedWidthMass26 (b : Nat) (hl : 26≤b) (hh : b<4*26) : WidthMass 26 b :=
  widthMass_of_coveredRow 26 b closedRow26 closedRow26_check hl hh
#print axioms closedWidthMass26
end RectangularH3.Centered.ResidueGridAudit
