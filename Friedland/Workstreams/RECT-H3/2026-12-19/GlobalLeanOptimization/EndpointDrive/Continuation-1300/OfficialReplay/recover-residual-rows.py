#!/usr/bin/env python3
"""Recreate selected historic per-row FINCASES source bytes, not proofs.

Arguments: fixed flat .lean input, verified flat SHA, new output directory,
optional mapping {ResidualModule: full historical source SHA}. The caller
chooses rows; this script never runs Lean nor installs an object.
"""
import argparse,hashlib,json,re
from pathlib import Path
a=argparse.ArgumentParser()
a.add_argument('source',type=Path)
a.add_argument('flat_sha256')
a.add_argument('output',type=Path)
a.add_argument('rows',nargs='+',type=int)
a.add_argument('--pins',type=Path)
b=a.parse_args()
sha=lambda x:hashlib.sha256(x).hexdigest()
data=b.source.read_bytes()
assert sha(data)==b.flat_sha256,'source identity changed'
m=re.fullmatch(r'ThirdAllocA(\d+)B(\d+)',b.source.stem)
assert m and int(m[1])>=21,'this historic template is only for singleton A≥21'
d='allocationsA'+m[1]+'B'+m[2]
pre,rest=data.decode('utf-8').split('\ndef '+d,1)
rows=rest.split(' := [\n',1)[1].split(']\n\ntheorem',1)[0].split(',\n')
assert rows and all(re.fullmatch(r'  \(\d+, \d+, \[.*\]\)',x) for x in rows)
pins=json.loads(b.pins.read_text()) if b.pins else {}
pre=pre.replace('import ThirdNumericAllocationPilotNext\n','import ThirdNumericAllocationPilotNext\nimport Mathlib.Tactic.FinCases\n',1)
written=[]
for i in sorted(set(b.rows)):
    assert 0<=i<len(rows)
    stem=f'{b.source.stem}Residual{i}'; n=f'{d}Residual{i}'
    body=pre+f'''
def {n} : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
{rows[i]}
]
theorem {n}_checked :
    {n}.all (fun x => decide (allocReceiptNext {m[1]} x.1 x.2.1 x.2.2))
    = true := by
  simp only [{n},List.all_cons,List.all_nil,Bool.and_true]
  apply decide_eq_true
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

#print axioms {n}_checked
end RectangularH3.EarlyTransport46
'''
    h=sha(body.encode())
    if stem in pins: assert h==pins[stem],f'{stem} historic source mismatch'
    written.append((stem,body,h,'source-exact' if stem in pins else 'candidate-only'))
b.output.mkdir(exist_ok=False)
for stem,src,h,status in written:
    (b.output/(stem+'.lean')).write_text(src,encoding='utf-8')
    print(stem,h,status,sep='\t')
