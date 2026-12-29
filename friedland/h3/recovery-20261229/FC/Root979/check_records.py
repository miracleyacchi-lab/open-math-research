"""Check the saved FC build records, in addition to replaying the Lean code."""
import csv
import hashlib
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('assertions must be enabled')
here=Path(__file__).resolve().parent

def read(rel):
    return (here/rel).read_text(encoding='utf-8')

def digest(rel):
    return hashlib.sha256((here/rel).read_bytes()).hexdigest()

items=read('modules.txt').split()
parts=[read(p+'.txt').split() for p in ('core','certificates','join')]
assert list(map(len,parts))==[22,170,6] and sum(parts,[])==items
assert len(items)==len(set(items))==198 and items[-1]=='Root979'
assert set(items)=={p.stem for p in (here/'source').glob('*.lean')}
rows=list(csv.reader(read('verification.tsv').splitlines(),delimiter='\t'))[1:]
assert [r[0] for r in rows]==items
objects=read('objects979.sha256').splitlines()
assert len(objects)==len(rows)
seen={'Init','Root951'}
root_axioms='depends on axioms: [propext, Classical.choice, Quot.sound]'
for (m,src,obj,lt,kt,rss),line in zip(rows,objects):
    code=read('source/'+m+'.lean')
    imports={s.split()[1] for s in code.splitlines() if s.startswith('import ')}
    assert imports<=seen, (m,imports-seen)
    if m in parts[1]:
        assert imports<=set(parts[0]),(m,imports)
    seen.add(m)
    assert src==digest('source/'+m+'.lean'),m
    assert line==obj+'  '+m+'.olean',m
    f='records/'+m+'.'
    assert read(f+'PASS').splitlines()==[src+'  '+m+'.lean',line],m
    a,b=[s.split() for s in read(f+'stats').splitlines()]
    assert a[:4]==[m+'.lean','lean','0',lt] and b[:4]==[m,'leanchecker','0',kt],m
    assert int(rss)==max(int(a[4]),int(b[4])),m
    log=read(f+'log')
    kernel=read(f+'kernel')
    assert 'replaying '+m in kernel.splitlines(),m
    assert not any(t in log+kernel for t in ('error:', 'warning:', 'sorryAx', 'Lean.ofReduceBool','Lean.ofReduceNat','Lean.trustCompiler')),m
    for s in log.splitlines():
        if 'depends on axioms:' in s:
            assert s.endswith(root_axioms),(m,s)
    if m=='Root979':
        assert log.count(root_axioms)==6
        for n in ['fullFC','last979','afterFC','residual979','exact979','upstream979']:
            assert "'RectangularH3.Unified269."+n+"' "+root_axioms in log,n
assert read('records/audit979.log').count('MATCH ')==3
assert 'Unexpected or missing modules 0' in read('records/graph979.check').splitlines()
print('Verified 198 source digests, object references, compilation and replay records.')
