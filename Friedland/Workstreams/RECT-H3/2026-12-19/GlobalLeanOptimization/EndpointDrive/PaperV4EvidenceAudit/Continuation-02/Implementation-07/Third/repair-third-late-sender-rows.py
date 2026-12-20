#!/usr/bin/env python3
from pathlib import Path
import re,sys
r=Path(sys.argv[1])
seals=r/'sealed'
for p in sorted((r/'ThirdGap160').glob('ThirdAllocA*Residual*.lean')):
 if not re.fullmatch(r'ThirdAllocA(?:27|29)B\d+Residual\d+',p.stem):continue
 if any((x/'receipt.json').exists() for x in seals.glob(p.stem+'-*')):continue
 s=p.read_text()
 if 'import Mathlib.Tactic.FinCases' in s: continue
 name=re.search(r'^def (\w+)',s,re.M)[1]
 old=' = true := by decide +kernel'
 assert s.count(old)==1
 (r/'ThirdNumericPreSplit'/p.name).write_text(s)
 s=s.replace('import ThirdNumericAllocationPilotNext','import ThirdNumericAllocationPilotNext\nimport Mathlib.Tactic.FinCases',1)
 s=s.replace(old,'''
    = true := by
  simp only ['''+name+''',List.all_cons,List.all_nil,Bool.and_true]
  apply decide_eq_true
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel''')
 p.write_text(s)
 print(p.name)
