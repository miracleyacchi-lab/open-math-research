#!/usr/bin/env python3
"""Exact relative cardinalities from already accepted Lean artifacts."""
import json,csv,argparse
from collections import defaultdict
from pathlib import Path
from count import records,interval,summary,digest
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('previous_count',type=Path,help='m54residual')
p.add_argument('fleet_overlap',type=Path,help='fleetResidual54')
p.add_argument('batch',type=Path,help='hash-bearing A16 checked packet')
p.add_argument('--write-mask',type=Path)
a=p.parse_args()

def pin(folder, name):
    tbl={name:h for h,name in (l.split('  ',1) for l in (folder/'SHA256SUMS').read_text().splitlines())}
    file=folder/name
    assert digest(file)==tbl[name]
    return file

masks=pin(a.previous_count,'Reports/MASKS.tsv')
pre=set()
with masks.open()as f:
    for q in csv.DictReader(f,delimiter='\t'):
        A,b,k,m=map(int,(q['a'],q['b'],q['keys'],q['deficit_mask']))
        assert m.bit_count()==k
        for e in range(m.bit_length()):
            if m>>e&1:
                key=A,b,e
                assert key not in pre
                pre.add(key)
assert summary(pre)==(14629,81582)
prior=pin(a.fleet_overlap,'overlay.json')
pr=json.loads(prior.read_text())
assert pr['sha256']['Reports/MASKS.tsv']==digest(masks)
partial={};full=set()
for x in pr['plain_keys']+pr['bounded_charts']:
    k=x['a'],x['b'],x['E']
    assert k not in partial and k not in full and k in pre
    lo,hi,R=interval(k)
    assert (lo,hi,R)==(x['lo'],x['hi'],x['R'])
    last=x.get('paid_to',hi)
    assert lo<=last<=hi
    if last==hi:full.add(k)
    else:partial[k]=last
before_keys=pre-full
removed_full=summary(full)[1]
removed_prefix=sum(f-interval(k)[0]+1 for k,f in partial.items())
left_triples=summary(before_keys)[1]-removed_prefix
assert (len(before_keys),left_triples)==(14429,80755)
assert removed_full+removed_prefix==pr['total_already_covered_triples']==827
leaf=pin(a.batch,'Early48BatchA16Novel54.lean')
log=leaf.with_suffix('.log').read_text()
assert "'RectangularH3.Middle48.validA16Novel54' depends on axioms: [propext]" in log
assert "'RectangularH3.Middle48.gridA16Novel54' depends on axioms: [propext, Classical.choice, Quot.sound]" in log
is_new=records(leaf)
new=set(is_new)
assert len(new)==len(is_new)==1148 and all(k[0]==16 for k in new)
assert new<=before_keys and not (new & partial.keys())
assert summary(new)==(1148,4348)
remain=before_keys-new
def scoped(keys):
    num=sum(max(0,interval(k)[1]-max(interval(k)[0]-1,partial.get(k,-1)))for k in keys)
    return len(keys),num
if a.write_mask:
    groups=defaultdict(list)
    for A,b,e in remain:groups[A,b].append(e)
    with a.write_mask.open('x')as f:
        print('a','b','keys','deficit_mask',sep='\t',file=f)
        for A in range(13,25):
            for b in range(A,65):
                r=groups[A,b]
                m=sum(1<<e for e in r)
                assert m.bit_count()==len(r)
                print(A,b,len(r),m,sep='\t',file=f)
print(json.dumps(dict(scope='prior specified gates plus the verified A16 batch; not global unknown cases',
    prior_file_sha256=digest(prior),base_file_sha256=digest(masks),
    source_sha256=digest(leaf),compile_log_sha256=digest(leaf.with_suffix('.log')),
    prior=list(scoped(before_keys)),A16_new=list(summary(new)),
    remaining=list(scoped(remain)),A16_remaining=list(scoped({k for k in remain if k[0]==16})),
    partial_interval_keys_still_present=len(partial)),indent=2))
