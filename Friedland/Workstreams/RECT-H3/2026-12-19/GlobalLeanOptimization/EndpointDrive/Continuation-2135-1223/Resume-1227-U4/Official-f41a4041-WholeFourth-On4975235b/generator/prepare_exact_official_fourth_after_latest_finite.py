#!/usr/bin/env python3
"""Select only the exact fourth port from the adopted latest parent.
No regeneration of any prior math proof or change to other input types.
Run only after receipt of the officially adopted finite root.
"""
from pathlib import Path
import argparse, re
p=argparse.ArgumentParser()
p.add_argument('--parent-source',required=True,type=Path)
p.add_argument('--first-five-source',required=True,type=Path)
p.add_argument('--parent-module',required=True)
p.add_argument('--old-first-five',required=True)
p.add_argument('--old-remaining',required=True)
p.add_argument('--parent-theorem',required=True)
p.add_argument('--out',required=True,type=Path)
p.add_argument('--parent-raw-sha',required=True)
args=p.parse_args()
w=Path(__file__).resolve().parent
old_scope="everyScopeOutsideTheTrueOriginalBank89Dec27 (fun a b c=>(RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c ∧ ¬ActualOriginalSixMarkWideSectorDec27 a b c) ∧ ¬ActualFourthQuadraticUpperRegionDec27 a b c)"
old_four="RootPortFourth198 ("+old_scope+")"
new_four="RootPortFourth198 (FourthTrueResidualAfterDualComplete16PeakAndBothOriginalChartsDec27 ("+old_scope+"))"
new_first="FirstFiveAfterWholeOriginalFourthShapeAndBothActualNativeChartsDec27"
new_remaining="RemainingAfterWholeOriginalFourthDualComplete16PeakAndBothNativeChartsDec27"
new_theorem="h3exact_iff_after_whole_original_fourth_dual_complete16_peak_and_both_native_charts_dec27"
def body(path,name):
    text=path.read_text()
    m=re.search(r"(?m)^def "+re.escape(name)+r"\s*:\s*Prop\s*:=\s*\n",text)
    if not m:raise ValueError(f"missing exact def {name} in {path}")
    end=re.search(r"(?m)^(?:def |theorem |private theorem |#check |end )",text[m.end():])
    return text[m.end():m.end()+(end.start() if end else len(text)-m.end())].strip()
ff=body(args.first_five_source,args.old_first_five)
assert ff.count(old_four)==1, "not the original adopted ad63 fourth port"
new_ff=ff.replace(old_four,new_four,1)
rest=body(args.parent_source,args.old_remaining)
assert rest.count(args.old_first_five)==1, "finite root does not preserve the exact adopted first five"
new_rest=rest.replace(args.old_first_five,new_first,1)
fragment=(w/'selected'/'U4ExactFourthAdditionalOriginalChartsFragmentDec27.WIP.lean').read_text()
src=f"""-- Adopted parent raw SHA: {args.parent_raw_sha}
import {args.parent_module}
import U4FourthExactOutsideOriginalComplete16PeakAndDualDec27

{fragment}

namespace RectangularH3.Backwards107.YearEnd
def {new_first} : Prop :=
 {new_ff}

def {new_remaining} : Prop :=
 {new_rest}

theorem {new_theorem} : H3Exact ↔ {new_remaining} := by
 have fourth := fourth_at_every_actual_scope_is_exactly_nonpay_for_dual_complete16_peak_and_both_original_charts_dec27 ({old_scope})
 have ff : {args.old_first_five} ↔ {new_first} :=
   and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr fourth Iff.rfl)))
 exact {args.parent_theorem}.trans (and_congr ff Iff.rfl)
#check @{new_theorem}
#print axioms {new_theorem}
end RectangularH3.Backwards107.YearEnd
"""
args.out.write_text(src)
print(args.out)
