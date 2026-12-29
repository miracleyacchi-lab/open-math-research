"""Verify saved sources, serialized object and proof records without a new Lean replay."""
from pathlib import Path as P
from hashlib import sha256
from collections import Counter
import csv, subprocess, sys
base=P(__file__).resolve().parent
u=base/'u2'; records=base/'records'; j=base/'join'
def digest(f):return sha256(f.read_bytes()).hexdigest()
def logs(f):
    v=f.read_text()
    assert not any(x in v for x in ['error:', 'warning:', 'sorryAx','Lean.ofReduce','trustCompiler']),f
    return v
for m in ['Rim994','Limits995','Direct996']:
    for rec in (u/(m+'.PASS')).read_text().splitlines():
        h,n=rec.split()
        assert digest(u/n)==h
    assert 'replaying '+m in logs(u/(m+'.kernel')).splitlines()
    assert 'depends on axioms' in logs(u/(m+'.log'))
    stats=(u/(m+'.stats')).read_text().splitlines()
    assert [line.split()[:3] for line in stats]==[[m+'.lean','lean','0'],[m,'leanchecker','0']]
print('U2 modules, logs and replay hashes verified.')
assert subprocess.check_output([sys.executable,str(u/'check-boundary.py')])==(u/'boundary.log').read_bytes()
rows=list(csv.DictReader((base/'old/registry.tsv').open(),delimiter='\t'))
assert len(set(r['name'] for r in rows))==8907==len(rows)
assert Counter(r['family'] for r in rows)==dict(env=8793,cache=86,previous=1,delta=27)
for r in rows:
    if r['family']=='delta':
        assert digest(base/'old'/r['path'])==r['sha256']
assert len((j/'heads992.txt').read_text().splitlines())==243
assert len((j/'extract992.txt').read_text().splitlines())==258
assert digest(j/'Root269.lean')==(records/'Root269.PASS').read_text().split()[0]
print('Old dependency registry and delta objects verified.')
stream=sha256()
with subprocess.Popen(['zstd','-dc',base/'Joined992.olean.zst'],stdout=subprocess.PIPE) as p:
    for block in iter(lambda:p.stdout.read(1<<20),b''):stream.update(block)
    assert p.wait()==0
v=stream.hexdigest()
assert v==(base/'Joined992.sha256').read_text().split()[0]
for rec in (records/'Joined992.PASS').read_text().splitlines():
    h,n=rec.split()
    assert h==(v if n=='Joined992.olean' else digest(j/n))
r=logs(records/'join992.log').splitlines()
assert 'baseline modules 14759' in r
assert sum(x.startswith('verified ') for x in r)==4476
for name in ['RectangularH3.Unified269.fullFC','RectangularH3.Upper.Ridge.fourth949']:
    assert 'verified '+name in r
for name in ['official983','noPremise983','exact992','official992']:
    assert any(x.startswith('KERNEL OK RectangularH3.Unified269.'+name+' : Iff ') for x in r)
for name in ['official983','official992']:
    assert 'AXIOMS RectangularH3.Unified269.'+name+' #[propext, Classical.choice, Quot.sound]' in r
assert r[-1]=='Kernel checked old root, U4, FC and three-input equivalence.'
print('Kernel report and joined object verified.',v)
if (records/'Checked992.PASS').exists():
    for rec in (records/'Checked992.PASS').read_text().splitlines():
        h,n=rec.split()
        assert h==(v if n=='Joined992.olean' else digest(records/n))
    assert 'replaying Joined992' in logs(records/'Joined992.kernel').splitlines()
    assert len((records/'current.stats').read_text().splitlines())==2
    print('Separate leanchecker report verified.')
