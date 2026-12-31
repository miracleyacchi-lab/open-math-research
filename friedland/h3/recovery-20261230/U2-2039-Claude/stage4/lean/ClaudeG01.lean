import G13Group
import G10Group
import CanonicalU2EveryTruePositiveResidue679ExactCriticalGridSelectedDec26
/-! The format (5,18,30,53): r = 53, r - c = 23.  The primitive period theorem
with j = 13, q = 30, m = 0 (13*53 = 689 ≤ 690 = 30*23) needs the Gale period
groups (13 rows, 30 points), (1 row, 0 points) and, since (53-30)%13 = 10 and
30*10/13 = 23, (10 rows, 23 points).  The two non-trivial groups are certified
modulo 251 in G13Group / G10Group and lifted to ℂ by `ClaudeGale.group`. -/
set_option Elab.async false
namespace RectangularH3.ClaudeU2
open RectangularH3.Gale

theorem emptyGroup : M2TruePeriodGroup6592135 5 18 53 1 0:=
  ⟨Fin.castLEEmb (by decide),fun _ t=>Fin.elim0 t,fun _ _=>0,fun _ _=>0,fun _ _ _ t=>Fin.elim0 t⟩

theorem g01 : GridSpan 5 18 30 53:=
  u2_the_true_original_primitive_period_and_at_most_one_positive_shared_tail_pay_every_critical_gale_row_dec26
    (a:=5) (b:=18) (c:=30) (r:=53) (j:=13) (q:=30) (m:=0) (by decide) (by decide) (by decide)
    RectangularH3.ClaudeGale.G13.grp emptyGroup (fun _=>RectangularH3.ClaudeGale.G10.grp)

#print axioms g01
end RectangularH3.ClaudeU2
