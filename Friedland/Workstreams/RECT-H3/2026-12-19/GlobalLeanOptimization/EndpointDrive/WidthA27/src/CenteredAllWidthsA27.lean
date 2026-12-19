import CenteredWidthCover
import CenteredGroupA27B027N04
import CenteredGroupA27B031N04
import CenteredGroupA27B035N04
import CenteredGroupA27B039N04
import CenteredGroupA27B043N04
import CenteredGroupA27B047N04
import CenteredGroupA27B051N04
import CenteredGroupA27B055N04
import CenteredGroupA27B059N04
import CenteredGroupA27B063N04
import CenteredGroupA27B067N04
import CenteredGroupA27B071N04
import CenteredGroupA27B075N04
import CenteredGroupA27B079N04
import CenteredGroupA27B083N04
import CenteredGroupA27B087N04
import CenteredGroupA27B091N04
import CenteredGroupA27B095N04
import CenteredGroupA27B099N04
import CenteredGroupA27B103N04
import CenteredGroupA27B107N01

namespace RectangularH3.Centered.ResidueGridAudit
def closedRow27 : List (MassBlock 27) := [
  MassBlock.ofNew group_27_27_4_ok,
  MassBlock.ofNew group_27_31_4_ok,
  MassBlock.ofNew group_27_35_4_ok,
  MassBlock.ofNew group_27_39_4_ok,
  MassBlock.ofNew group_27_43_4_ok,
  MassBlock.ofNew group_27_47_4_ok,
  MassBlock.ofNew group_27_51_4_ok,
  MassBlock.ofNew group_27_55_4_ok,
  MassBlock.ofNew group_27_59_4_ok,
  MassBlock.ofNew group_27_63_4_ok,
  MassBlock.ofNew group_27_67_4_ok,
  MassBlock.ofNew group_27_71_4_ok,
  MassBlock.ofNew group_27_75_4_ok,
  MassBlock.ofNew group_27_79_4_ok,
  MassBlock.ofNew group_27_83_4_ok,
  MassBlock.ofNew group_27_87_4_ok,
  MassBlock.ofNew group_27_91_4_ok,
  MassBlock.ofNew group_27_95_4_ok,
  MassBlock.ofNew group_27_99_4_ok,
  MassBlock.ofNew group_27_103_4_ok,
  MassBlock.ofNew group_27_107_1_ok]
theorem closedRow27_check : massRowCovered 27 closedRow27=true := by decide +kernel
theorem closedWidthMass27 (b : Nat) (hl : 27≤b) (hh : b<4*27) : WidthMass 27 b :=
  widthMass_of_coveredRow 27 b closedRow27 closedRow27_check hl hh
#print axioms closedWidthMass27
end RectangularH3.Centered.ResidueGridAudit
