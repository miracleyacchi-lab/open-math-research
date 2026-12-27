"""Generate a new high-pivot iff only from the exact finally chosen first-leaf root.
No use of a provisional source, implicit reservation, global cut or input count."""
from pathlib import Path as P
import sys,hashlib,re
root=P(__file__).resolve().parent
p=P(sys.argv[1]).resolve()
ob=P(sys.argv[2]).resolve()
assert ob.stem==p.stem and hashlib.sha256(ob.read_bytes()).hexdigest()==sys.argv[3], "need accepted object and exact SHA"
s=p.read_text()
def named(src,pat):
 x=re.findall(pat,src,re.M);assert len(x)==1,(pat,x);return x[0]
first=named(s,r'^def (CurrentFive\w+) : Prop :=')
rem=named(s,r'^def (RemainingActual\w+) : Prop :=')
origroot=named(s,r'^theorem (strongest_actual_\w+) :')
origend=named(s,r'^theorem (terminal_actual_h3_\w+)\b')
assert 'H3Exact ↔ '+rem in s
old='U2OriginalHighNonpayRawOnlyAtSmallTrueDefectOrTheSmallUpperBoxDec26'
assert s.count(old)==2
b=s[s.index('def '+first):s.index('theorem '+origroot)]
term=s[s.index('theorem '+origend):s.index('\n#check')]
rec='original_first_and_finite_scopes_unchanged_with_all_true_native_pivots_in_the_actual_second_high_arm_dec27'
nam1='CurrentFirstFiveAfterActualU1WithTheFullHighPivotGateDec27'
nam2='RemainingAfterActualU1AndTheUnboundedActualU2HighPivotDec27'
terminal='terminal_h3_after_actual_u1_and_all_true_native_u2_high_integer_pivots_dec27'
new='U2OriginalHighNonpayAtAllTrueVariableIntegerPivotsDec26'
def repl(t):return t.replace(old,new).replace(first,nam1).replace(rem,nam2).replace(origroot,rec).replace(origend,terminal)
source=f'import {p.stem}\nimport U2EachActualHighNonpayResidualUnderTheOriginalSecondInputAtEveryUnboundedOldIntegerPivotNowNeedsOnlyTheNativeNarrowDefectAtThatSameCriticalRankDec26\nnamespace RectangularH3.Backwards107.YearEnd\n\n'+repl(b)
P0='RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26'
assert new+' '+P0 in source
source+=f'''theorem {rec} : H3Exact ↔ {nam2} := by
 have old := {origroot}
 have branch := (u2_at_every_original_scope_the_true_high_nonpay_branch_is_equivalent_to_the_actual_raw_gate_only_below_one_third_for_b_at_least_fifty_five_and_one_half_for_b_at_least_forty_five_dec26 {P0}).symm.trans
   (u2_the_original_high_nonpay_input_at_every_exact_scope_only_remains_at_simultaneously_small_true_defect_for_every_unbounded_admissible_native_integer_pivot_dec26 {P0})
 constructor
 · intro h
   obtain ⟨⟨u1,⟨u2a,u2b⟩,u3,u4,u5⟩,A,B,C⟩:=old.mp h
   exact ⟨⟨u1,⟨u2a,branch.mp u2b⟩,u3,u4,u5⟩,A,B,C⟩
 · rintro ⟨⟨u1,⟨u2a,u2b⟩,u3,u4,u5⟩,A,B,C⟩
   exact old.mpr ⟨⟨u1,⟨u2a,branch.mpr u2b⟩,u3,u4,u5⟩,A,B,C⟩

'''
source+=repl(term)+'\nend RectangularH3.Backwards107.YearEnd\n'
f=root/'selected/ActualU1CurrentAndAllU2IntegerPivotHighExactDec27.lean'
if f.exists():assert f.read_text()==source,'an accepted branch should not be overwritten'
else:f.write_text(source)
print(f,hashlib.sha256(f.read_bytes()).hexdigest())
