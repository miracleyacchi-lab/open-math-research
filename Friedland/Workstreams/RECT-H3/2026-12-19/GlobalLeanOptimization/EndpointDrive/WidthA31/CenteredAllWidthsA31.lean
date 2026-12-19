import CenteredWidthCover
import CenteredGroupA31B031N04
import CenteredGroupA31B035N04
import CenteredGroupA31B039N04
import CenteredGroupA31B043N04
import CenteredGroupA31B047N04
import CenteredGroupA31B051N04
import CenteredGroupA31B056N04
import CenteredGroupA31B060N04
import CenteredGroupA31B064N04
import CenteredGroupA31B068N04
import CenteredGroupA31B072N04
import CenteredGroupA31B076N04
import CenteredGroupA31B080N04
import CenteredGroupA31B084N04
import CenteredGroupA31B088N04
import CenteredGroupA31B092N04
import CenteredGroupA31B096N04
import CenteredGroupA31B100N04
import CenteredGroupA31B104N04
import CenteredGroupA31B108N04
import CenteredGroupA31B112N04
import CenteredGroupA31B116N04
import CenteredGroupA31B120N02
import CenteredGroupA31B122N02
import CenteredPairedWidthBatch02

namespace RectangularH3.Centered.ResidueGridAudit
def closedRow31 : List (MassBlock 31) := [
  MassBlock.ofNew group_31_31_4_ok,
  MassBlock.ofNew group_31_35_4_ok,
  MassBlock.ofNew group_31_39_4_ok,
  MassBlock.ofNew group_31_43_4_ok,
  MassBlock.ofNew group_31_47_4_ok,
  MassBlock.ofNew group_31_51_4_ok,
  MassBlock.ofOldWidth ok_31_55,
  MassBlock.ofNew group_31_56_4_ok,
  MassBlock.ofNew group_31_60_4_ok,
  MassBlock.ofNew group_31_64_4_ok,
  MassBlock.ofNew group_31_68_4_ok,
  MassBlock.ofNew group_31_72_4_ok,
  MassBlock.ofNew group_31_76_4_ok,
  MassBlock.ofNew group_31_80_4_ok,
  MassBlock.ofNew group_31_84_4_ok,
  MassBlock.ofNew group_31_88_4_ok,
  MassBlock.ofNew group_31_92_4_ok,
  MassBlock.ofNew group_31_96_4_ok,
  MassBlock.ofNew group_31_100_4_ok,
  MassBlock.ofNew group_31_104_4_ok,
  MassBlock.ofNew group_31_108_4_ok,
  MassBlock.ofNew group_31_112_4_ok,
  MassBlock.ofNew group_31_116_4_ok,
  MassBlock.ofNew group_31_120_2_ok,
  MassBlock.ofNew group_31_122_2_ok]
theorem closedRow31_check : massRowCovered 31 closedRow31=true := by decide +kernel
theorem closedWidthMass31 (b : Nat) (hl : 31≤b) (hh : b<4*31) : WidthMass 31 b :=
  widthMass_of_coveredRow 31 b closedRow31 closedRow31_check hl hh
#print axioms closedWidthMass31
end RectangularH3.Centered.ResidueGridAudit
