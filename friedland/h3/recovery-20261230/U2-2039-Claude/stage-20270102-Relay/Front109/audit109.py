"""Cross-check the cumulative archive. This reproduces the bookkeeping, not the Lean proof."""
from pathlib import Path
from hashlib import sha256
import csv, math, re
root=Path(__file__).resolve().parent
modules=(root/'modules.txt').read_text().split()+(root/'extra-modules.txt').read_text().split()
assert len(modules)==len(set(modules))==569
table=[tuple(map(int,row[:3])) for row in csv.reader((root/'base/allbounds/complete.csv').open())]
assert len(set(table))==len(table)==56018
seen=set()
rows={}
for name in modules:
    f=root/'work'/name
    text=f.with_suffix('.lean').read_text()
    chk=f.with_suffix('.check').read_text()
    log=f.with_suffix('.log').read_text()
    assert chk.strip().endswith('replaying '+name),name
    assert not re.search(r'sorryAx|Lean.ofReduce|trustCompiler|error:|warning:',log+chk),name
    assert not re.search(r'(^|\s)(sorry|admit|axiom|native_decide|implemented_by|unsafe)(\s|$)',text),name
    for dep in re.findall(r'^import (\w+)',text,re.M):
        if dep in modules:assert dep in seen,(name,dep)
        elif dep.startswith('U2'):assert (root/f'base/lean/{dep}.lean').exists(),(name,dep)
    seen.add(name)
    match=re.fullmatch(r'U2(?:P|Double|T|V)(\d+)_(\d+)_(\d+)',name)
    if match:
        t=tuple(map(int,match.groups()))
        assert t in table and t not in rows
        rows[t]=name
assert len(rows)==109
rem=set(table)-rows.keys()
assert len(rem)==55909 and min(map(math.prod,rem))==1960 and (5,14,28) in rem
with (root/'cases109.csv').open() as f:
    index=list(csv.DictReader(f))
assert len(index)==109
assert {tuple(int(r[k]) for k in 'abc'):r['certificate'] for r in index}==rows
for row in index:
    a,b,c=map(int,[row[k] for k in 'abc'])
    assert int(row['volume'])==a*b*c and int(row['r'])==(a*b*c+a+b+c-3)//(a+b+c-2)
axioms=re.findall(r'depends on axioms: \[(.*?)\]',(root/'work/U2Front109.log').read_text())
assert len(axioms)==22
assert all(set(a.split(', '))<={'propext','Quot.sound','Classical.choice'} for a in axioms)
assert sha256((root/'base/reference/Friedland-V24.tex').read_bytes()).hexdigest()=='786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7'
print('Checked',len(seen),'module records and',len(axioms),'axiom reports')
print('Table rows',len(table),'direct certificates',len(rows),'remaining before Narrow.Left',len(rem),
      'minimum remaining volume',min(map(math.prod,rem)))
