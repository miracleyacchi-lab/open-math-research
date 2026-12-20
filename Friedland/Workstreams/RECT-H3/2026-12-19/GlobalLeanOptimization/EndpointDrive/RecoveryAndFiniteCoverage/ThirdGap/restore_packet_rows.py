"""Recover the original third-gap allocation source bytes without running Lean."""
from pathlib import Path
from collections import defaultdict
import csv, json, sys, re, hashlib
drive, out = map(Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
data=json.loads((drive/'G29SparsePeelingAndPairedPhase/Certificates/PAD101-ALLOCATIONS.json').read_bytes())
assert len(data)==383
rows_by_a=defaultdict(list)
pilots={(9,10),(9,18),(9,19),(9,23)}
allrows={(a,b) for a,b,_ in data}
assert len(allrows)==383 and pilots<=allrows
for a,b,record in data:
    if (a,b) in pilots: continue
    L=a+b-2;c=a+b+1
    n=L+c;R=(a*b*c+n-1)//n
    rows_by_a[a].append((b,R,record))
manifest=[]; grouped={}
for a,rows in sorted(rows_by_a.items()):
    rows.sort()
    for k,lo in enumerate(range(0,len(rows),8)):
        group=rows[lo:lo+8]
        tag=f'A{a}B{k}'; name=f'ThirdAlloc{tag}'
        body=',\n'.join(f'  ({b}, {r}, ['+', '.join('('+','.join(map(str,x))+')' for x in arr)+'])' for b,r,arr in group)
        s=f"""import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocations{tag} : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
{body}]

theorem allocations{tag}_checked :
    allocations{tag}.all (fun x => decide (allocReceiptNext {a} x.1 x.2.1 x.2.2)) = true := by
  decide +kernel

theorem allocations{tag}_receipt {{b r : ℕ}} {{arr : List (ℕ × ℕ × ℕ)}}
    (h : (b,r,arr) ∈ allocations{tag}) : allocReceiptNext {a} b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocations{tag}_checked _ h)

#print axioms allocations{tag}_receipt
end RectangularH3.EarlyTransport46
"""
        f=out/(name+'.lean')
        raw=s.encode()
        if f.exists(): assert f.read_bytes()==raw, f
        else: f.write_bytes(raw)
        grouped[name]={(a,b) for b,_,_ in group}
        manifest.append((name,hashlib.sha256(raw).hexdigest()))
original_list=(drive/'ImplementationFirstFullQueues/Replay/alloc-module.list').read_text().splitlines()
assert list(grouped)==original_list
p=drive/'ActualFrontAndCoverage/ThirdGap/ThirdFiniteAllocationGridLatestNext.lean'
imports=re.findall(r'^import (ThirdAllocA\d+B\d+)$',p.read_text(),re.M)
covered=pilots|set().union(*(grouped[n] for n in imports))
assert len(covered)==223
known=0
for n,_ in manifest:
    for original in drive.rglob(n+'.lean'):
        old=original.read_bytes()
        # Audit same record keys and exact payload. White-space is not used as proof identity.
        new=(out/(n+'.lean')).read_bytes()
        assert re.sub(rb'\s+',b'',old)==re.sub(rb'\s+',b'',new),original
        if old==new: known+=1
def read_mask(name):
    src=(drive/'ThirdCenteredAndG29Singleton74/ThirdNegativeArithmeticData.lean').read_text()
    mt=re.search(r'def '+name+r' : Array Nat := #\[(.*?)\]',src,re.S)
    assert mt is not None
    raw=[int(x,16) for x in re.findall(r'0x[0-9a-f]+',mt[1])]
    assert len(raw)==116
    return {(a,b) for a,v in enumerate(raw) for b in range(v.bit_length()) if (v>>b)&1}
U=read_mask('unifiedMasks'); W=read_mask('wingMasks'); R=read_mask('remainingMasks')
four={(13,27),(14,49),(15,31),(18,37)}
assert (len(U),len(W),len(R))==(8094,125,387)
assert len(U|W|R)==8606 and R==allrows|four and not (allrows&four)
wing_scope={(a,b) for a,b in U|W|R if 13<=a<=24 and b<=64}
maskhits={x for x in U|W|R if (lambda d,t:t<=2 or t+1==d)(2*sum(x)-1,x[0]*x[1]%(2*sum(x)-1))}
assert not maskhits
assert R&wing_scope==four and W<=wing_scope and not (covered&wing_scope)
left=R-covered-four
assert len(left)==160
(out/'restored-source-sha256.tsv').write_text(''.join(f'{n}\t{h}\n' for n,h in manifest))
(out/'covered223.tsv').write_text('a\tb\n'+''.join(f'{a}\t{b}\n' for a,b in sorted(covered)))
(out/'residual160.tsv').write_text('a\tb\n'+''.join(f'{a}\t{b}\n' for a,b in sorted(left)))
print('source rows:',len(allrows),'batches:',len(manifest),'byte-identical archived copies:',known)
print('historical finite negative:',len(U|W|R),'unified:',len(U),'wing explicit:',len(W))
print('historical wing scope inside unified:',len(U&wing_scope),'in remaining:',len(R&wing_scope))
print('Wing actual scope removes these remaining historical points:',sorted(four))
print('matching residue hits in this *negative* list:',len(maskhits))
print('known actual allocation entries:',len(covered),'remaining:',len(left))
print('Not a census of the positive thin branch, all Archive cases, or the official H3 root.')
