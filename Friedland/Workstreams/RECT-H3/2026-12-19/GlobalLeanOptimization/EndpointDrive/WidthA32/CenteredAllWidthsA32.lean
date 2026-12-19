import CenteredWidthCover
import CenteredGroupA32B032N04
import CenteredGroupA32B036N04
import CenteredGroupA32B040N04
import CenteredGroupA32B044N04
import CenteredGroupA32B048N04
import CenteredGroupA32B052N04
import CenteredGroupA32B056N04
import CenteredGroupA32B060N04
import CenteredGroupA32B064N04
import CenteredGroupA32B068N04
import CenteredGroupA32B072N04
import CenteredGroupA32B076N04
import CenteredGroupA32B080N04
import CenteredGroupA32B084N04
import CenteredGroupA32B088N04
import CenteredGroupA32B092N04
import CenteredGroupA32B096N04
import CenteredGroupA32B100N04
import CenteredGroupA32B104N04
import CenteredGroupA32B108N04
import CenteredGroupA32B112N04
import CenteredGroupA32B116N04
import CenteredGroupA32B120N04
import CenteredGroupA32B124N02
import CenteredGroupA32B126N02

namespace RectangularH3.Centered.ResidueGridAudit
def closedRow32 : List (MassBlock 32) := [
  MassBlock.ofNew group_32_32_4_ok,
  MassBlock.ofNew group_32_36_4_ok,
  MassBlock.ofNew group_32_40_4_ok,
  MassBlock.ofNew group_32_44_4_ok,
  MassBlock.ofNew group_32_48_4_ok,
  MassBlock.ofNew group_32_52_4_ok,
  MassBlock.ofNew group_32_56_4_ok,
  MassBlock.ofNew group_32_60_4_ok,
  MassBlock.ofNew group_32_64_4_ok,
  MassBlock.ofNew group_32_68_4_ok,
  MassBlock.ofNew group_32_72_4_ok,
  MassBlock.ofNew group_32_76_4_ok,
  MassBlock.ofNew group_32_80_4_ok,
  MassBlock.ofNew group_32_84_4_ok,
  MassBlock.ofNew group_32_88_4_ok,
  MassBlock.ofNew group_32_92_4_ok,
  MassBlock.ofNew group_32_96_4_ok,
  MassBlock.ofNew group_32_100_4_ok,
  MassBlock.ofNew group_32_104_4_ok,
  MassBlock.ofNew group_32_108_4_ok,
  MassBlock.ofNew group_32_112_4_ok,
  MassBlock.ofNew group_32_116_4_ok,
  MassBlock.ofNew group_32_120_4_ok,
  MassBlock.ofNew group_32_124_2_ok,
  MassBlock.ofNew group_32_126_2_ok]
theorem closedRow32_check : massRowCovered 32 closedRow32=true := by decide +kernel
theorem closedWidthMass32 (b : Nat) (hl : 32≤b) (hh : b<4*32) : WidthMass 32 b :=
  widthMass_of_coveredRow 32 b closedRow32 closedRow32_check hl hh
#print axioms closedWidthMass32
end RectangularH3.Centered.ResidueGridAudit
