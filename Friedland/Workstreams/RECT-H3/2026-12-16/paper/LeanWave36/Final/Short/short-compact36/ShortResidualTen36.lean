import ShortRosterCons36
import AopRoster10W27
import SeedThin10_14_16Certification
import SeedThin10_25_29Certification
import Character10_31_38W28Grid
import Character10_71_73W28Grid
import Mixed10_92_97W29Grid

/-! Only the seven-entry residual list in AopRoster10W27 is unfolded.
No historical intermediate drop theorem is an import. -/
namespace RectangularH3.SubmissionWave36
open SubmissionWave27

theorem ten_pair36 : AllSeeds 10 tenOld27 ↔ AllSeeds 10 [(133,3),(154,1)] := by
  refine ten_roster_iff27.trans ?_
  rw [ten_remainder_exact27]
  refine (popSeed (a:=10) (b:=14) (d:=2) QuotientBinary.seed_10_14_16).trans ?_
  refine (popSeed (a:=10) (b:=25) (d:=4) QuotientBinary.seed_10_25_29).trans ?_
  refine (popSeed (a:=10) (b:=31) (d:=7) OrbitFixed28.char_grid_10_31_38).trans ?_
  refine (popSeed (a:=10) (b:=71) (d:=2) OrbitFixed28.char_grid_10_71_73).trans ?_
  exact popSeed (a:=10) (b:=92) (d:=5) OrbitFixed28.Five.Radix29.radix_grid_10_92_97

#print axioms ten_pair36
end RectangularH3.SubmissionWave36
