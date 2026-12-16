import ShortRosterCons36
import AopRoster12W27
import Character12_23_25W28Grid
import Five12_30_37W28Grid
import Five12_46_54W28Grid
import Five12_49_54W28Grid
import Five12_62_65W28Grid
import Zip12_69_70W29Grid
import Zip12_89_95W29Grid

/-! The initial nine-key equality is reused once. Each concrete GridSpan
then discharges precisely the head entry; there is no endpoint monotonicity. -/
namespace RectangularH3.SubmissionWave36
open SubmissionWave27

theorem twelve_pair36 : AllSeeds 12 twelveOld27 ↔ AllSeeds 12 [(120,4),(139,2)] := by
  refine twelve_roster_iff27.trans ?_
  rw [twelve_remainder_exact27]
  refine (popSeed (a:=12) (b:=23) (d:=2) OrbitFixed28.char_grid_12_23_25).trans ?_
  refine (popSeed (a:=12) (b:=30) (d:=7) OrbitFixed28.Five.anchored_grid_12_30_37).trans ?_
  refine (popSeed (a:=12) (b:=46) (d:=8) OrbitFixed28.Five.anchored_grid_12_46_54).trans ?_
  refine (popSeed (a:=12) (b:=49) (d:=5) OrbitFixed28.Five.anchored_grid_12_49_54).trans ?_
  refine (popSeed (a:=12) (b:=62) (d:=3) OrbitFixed28.Five.anchored_grid_12_62_65).trans ?_
  refine (popSeed (a:=12) (b:=69) (d:=1) OrbitFixed28.Five.Packed.zipped_grid_12_69_70).trans ?_
  exact popSeed (a:=12) (b:=89) (d:=6) OrbitFixed28.Five.Packed.zipped_grid_12_89_95

#print axioms twelve_pair36
end RectangularH3.SubmissionWave36
