from pathlib import Path
import re
R=Path('/workspace/scratch/2ad3bf610b58')
W=R/'u4-1227'
dest=W/'official-initial4-on-caba90c6/source'
prev=R/'finite-high-1227/fc16/official-both-finite-original-rank-caps-on-next-adopted-U5-v40/official-on-actual-0fc18f7f/cold/source/OfficialTwoNativeRankBoundsA1045B7195WithEveryOtherGenuinePortFrom0FC18F7FDec27.lean'
p=R/'h3-recovery-1227/u5-port-join/final-reusable-fifth-scope-bridge-all-low-all420-both-original-upper-rank-families/formal-on-adopted-50fc4946-R4-explicit-universal/OriginalH3OnTheVerifiedNativeFirstAndThreeFiniteCapsAfterAllFifthLowAll420AndBothUpperRealGeometriesDec27.lean'
src=p.read_text()
oldFirst='FirstThroughFifthRetainingOnlyTheOriginalUnpaidHighAfterAll420AndBothBankFamiliesDec27'
newFirst='FirstThroughFifthOnTheActualFiniteCapsWithTheEntireOriginalInitialFourDec27'
oldScope='FourthTrueResidualAfterDualComplete16PeakAndBothOriginalChartsDec27 (everyScopeOutsideTheTrueOriginalBank89Dec27 (fun a b c=>(RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c ∧ ¬ActualOriginalSixMarkWideSectorDec27 a b c) ∧ ¬ActualFourthQuadraticUpperRegionDec27 a b c))'
newScope='(fun a b c=>('+oldScope+') a b c ∧ ¬OriginalInitialFourActualPaidScopeDec27 a b c)'
first=re.search(fr'def {oldFirst} : Prop :=\n(.*?)\n\ndef ',src,re.S).group(1)
assert first.count(oldScope)==1
new=first.replace(oldScope,newScope)
assert new.replace(newScope,oldScope)==first
oldR='OriginalRemainingAfterTheTwoSharperNativeFiniteCapsOn0fc18f7fDec27'
newR='OriginalRemainingAfterTheCheckedEntireOriginalInitialFourOnActualFiniteCapsDec27'
oldRsrc=re.search(fr'def {oldR} : Prop :=\n(.*?)\ntheorem ',prev.read_text(),re.S).group(1)
assert oldRsrc.count(oldFirst)==1
rest=oldRsrc.replace(oldFirst,newFirst)
assert rest.replace(newFirst,oldFirst)==oldRsrc
module='OfficialH3OnActualLatestFiniteCapsAfterExactWholeOriginalInitialFourDec27'
theorem='original_h3_after_the_verified_whole_original_initial_four_with_every_other_actual_slot_on_caba90c6_dec27'
txt=f'''import OfficialTwoNativeRankBoundsA1045B7195WithEveryOtherGenuinePortFrom0FC18F7FDec27
import U4OriginalInitialFourWholeGridDec27
namespace RectangularH3.Backwards107.YearEnd

def {newFirst} : Prop :=
{new}

def {newR} : Prop :=
{rest}

theorem {theorem} :
 H3Exact ↔ {newR} := by
 have fourth := fourth_at_every_actual_scope_is_exactly_nonpay_for_original_initial_four_dec27 ({oldScope})
 have ff : {oldFirst} ↔ {newFirst} :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr fourth Iff.rfl)))
 exact original_h3exact_iff_same_everywhere_after_two_finite_rank_ceiling_improvements_on_0fc18f7f_dec27.trans (and_congr ff Iff.rfl)
#check @{theorem}
#print axioms {theorem}
end RectangularH3.Backwards107.YearEnd
'''
(dest/f'{module}.lean').write_text(txt)
audit=f'''import {module}
open RectangularH3.Backwards107.YearEnd
#check @{theorem}
#print axioms {theorem}
example : H3Exact ↔ {newR} := {theorem}
'''
(dest/f'Audit{module}.lean').write_text(audit)
print('Only fourth scope changed, all 3 other first-through-fifth fields and remaining fifth + finite A/B/C frozen.')
