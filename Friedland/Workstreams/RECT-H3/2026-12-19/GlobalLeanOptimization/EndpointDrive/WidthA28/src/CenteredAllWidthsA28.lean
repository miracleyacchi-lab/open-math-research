import CenteredWidthCover
import CenteredGroupA28B028N04
import CenteredGroupA28B032N04
import CenteredGroupA28B036N04
import CenteredGroupA28B040N04
import CenteredGroupA28B044N04
import CenteredGroupA28B048N04
import CenteredGroupA28B052N04
import CenteredGroupA28B056N04
import CenteredGroupA28B060N04
import CenteredGroupA28B064N04
import CenteredGroupA28B068N04
import CenteredGroupA28B072N04
import CenteredGroupA28B076N04
import CenteredGroupA28B080N04
import CenteredGroupA28B084N04
import CenteredGroupA28B088N04
import CenteredGroupA28B092N04
import CenteredGroupA28B096N04
import CenteredGroupA28B100N04
import CenteredGroupA28B104N04
import CenteredGroupA28B108N04

namespace RectangularH3.Centered.ResidueGridAudit
def closedRow28 : List (MassBlock 28) := [
  MassBlock.ofNew group_28_28_4_ok,
  MassBlock.ofNew group_28_32_4_ok,
  MassBlock.ofNew group_28_36_4_ok,
  MassBlock.ofNew group_28_40_4_ok,
  MassBlock.ofNew group_28_44_4_ok,
  MassBlock.ofNew group_28_48_4_ok,
  MassBlock.ofNew group_28_52_4_ok,
  MassBlock.ofNew group_28_56_4_ok,
  MassBlock.ofNew group_28_60_4_ok,
  MassBlock.ofNew group_28_64_4_ok,
  MassBlock.ofNew group_28_68_4_ok,
  MassBlock.ofNew group_28_72_4_ok,
  MassBlock.ofNew group_28_76_4_ok,
  MassBlock.ofNew group_28_80_4_ok,
  MassBlock.ofNew group_28_84_4_ok,
  MassBlock.ofNew group_28_88_4_ok,
  MassBlock.ofNew group_28_92_4_ok,
  MassBlock.ofNew group_28_96_4_ok,
  MassBlock.ofNew group_28_100_4_ok,
  MassBlock.ofNew group_28_104_4_ok,
  MassBlock.ofNew group_28_108_4_ok]
theorem closedRow28_check : massRowCovered 28 closedRow28=true := by decide +kernel
theorem closedWidthMass28 (b : Nat) (hl : 28≤b) (hh : b<4*28) : WidthMass 28 b :=
  widthMass_of_coveredRow 28 b closedRow28 closedRow28_check hl hh
#print axioms closedWidthMass28
end RectangularH3.Centered.ResidueGridAudit
