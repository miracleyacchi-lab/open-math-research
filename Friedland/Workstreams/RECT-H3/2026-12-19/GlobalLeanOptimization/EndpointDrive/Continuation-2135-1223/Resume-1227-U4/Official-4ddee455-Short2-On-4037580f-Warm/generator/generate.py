from pathlib import Path
import re,hashlib
R=Path('/workspace/scratch/2ad3bf610b58')
W=R/'u4-1227'
D=W/'official-short2-on-parity-FC-candidate/source'
P=W/'official-initial4-on-caba90c6/cold-source-from-remote/source/OfficialH3OnActualLatestFiniteCapsAfterExactWholeOriginalInitialFourDec27.lean'
F=R/'finite-high-1227/fc16/official-sharp-parity-only-on-same-FC-v45/official-on-actual-48153838/warm/source/ActualOriginalFiniteCOnlyAboveTheSharpParityFloorOnTheWholeOriginalFourthAndBothGenuineFiniteCapsDec27.lean'
s=P.read_text();f=F.read_text()
oldFirst='FirstThroughFifthOnTheActualFiniteCapsWithTheEntireOriginalInitialFourDec27'
newFirst='FirstThroughFifthOnTheSharpParityFCWithOriginalMiddleTwoAndInitialFourDec27'
oldR='OriginalRemainingAfterOnlyReplacingTheRealFiniteCFloorByItsParitySharpThresholdDec27'
newR='OriginalRemainingWithTheOriginalMiddleTwoOnTheSharpParityFCDec27'
first=re.search(fr'def {oldFirst} : Prop :=\n(.*?)\n\ndef ',s,re.S).group(1)
oldscope=re.search(r'RootPortFourth198 (.*?) ∧\n RootPortFifth198',first,re.S).group(1)
newscope='(fun a b c=>('+oldscope+') a b c ∧ ¬OriginalPaid27MiddleTwoDec27 a b c)'
old= 'RootPortFourth198 '+oldscope
new= 'RootPortFourth198 '+newscope
assert first.count(old)==1
newFirstSrc=first.replace(old,new);assert newFirstSrc.replace(new,old)==first
oldRsrc=re.search(fr'def {oldR} : Prop :=\n(.*?)\n\ntheorem ',f,re.S).group(1)
assert oldRsrc.count(oldFirst)==1
newRsrc=oldRsrc.replace(oldFirst,newFirst);assert newRsrc.replace(newFirst,oldFirst)==oldRsrc
module='OfficialH3OnTheActualSharpParityFCAndBothTrueFiniteCapsWithTheWholeOriginalMiddleTwoFourthDec27'
theorem='original_h3_after_the_true_original_middle_two_fourth_and_every_other_live_sharp_parity_finite_slot_dec27'
txt=f'''import ActualOriginalFiniteCOnlyAboveTheSharpParityFloorOnTheWholeOriginalFourthAndBothGenuineFiniteCapsDec27
import U4OriginalShort2WholeMiddleTwoAsActualEveryScopeDec27
namespace RectangularH3.Backwards107.YearEnd

def {newFirst} : Prop :=
{newFirstSrc}

def {newR} : Prop :=
{newRsrc}

theorem {theorem} : H3Exact ↔ {newR} := by
 have fourth := fourth_at_every_actual_scope_is_exactly_nonpay_for_original_middle_two_dec27 ({oldscope})
 have ff : {oldFirst} ↔ {newFirst} :=
   and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr fourth Iff.rfl)))
 exact original_h3exact_after_the_single_parity_sharp_finite_c_guard_on_the_adopted_checked_root_dec27.trans (and_congr ff Iff.rfl)
#check @{theorem}
#print axioms {theorem}
end RectangularH3.Backwards107.YearEnd
'''
(D/f'{module}.lean').write_text(txt)
audit=f'''import {module}
open RectangularH3.Backwards107.YearEnd
#check @{theorem}
#print axioms {theorem}
example : RectangularH3.H3Exact ↔ {newR} := {theorem}
'''
(D/f'Audit{module}.lean').write_text(audit)
(D.parent/'parent-source-pin.txt').write_text(hashlib.sha256(f.encode()).hexdigest()+' '+str(F)+'\n')
print('Only original fourth scope intersected with original MiddleTwo nonpay. Other first, second, third, fifth, and finite A/B/C byte text preserved.')
