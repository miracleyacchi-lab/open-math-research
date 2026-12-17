"""Extract only the 125 required historic AOP roots from the verified Wing
source archive, then share subproofs of the identical seven-parameter type.

This script performs no new rank check, geometric search, or donor balancing.
The result is untrusted input for the existing typed Lean split checker."""
import re,sys,hashlib,csv
from pathlib import Path

# Input exact scope from verification audit with full Lean witnesses.
# The 4 joint formats were replayed earlier; never check their proofs here.
joint={(19,22,42),(20,20,41),(24,24,49)}
pin=Path(sys.argv[1])
want={}
for r in csv.DictReader(pin.read_text().splitlines(),delimiter='\t'):
    abc=tuple(int(r[k]) for k in ('a','b','c'))
    if abc not in joint: want[abc]=r
assert len(want)==125
wanted_files={r['originalArchive'] for r in want.values()}
selected={}
raw_keys={}
base_ty=[(1,1,1,1,0,0,0),(1,1,1,0,0,0,1),(1,1,1,0,0,1,1),(2,2,3,0,3,3,0)]
sources=Path(sys.argv[2])
index_path=Path(sys.argv[3])
pins={r['file']:r for r in csv.DictReader(index_path.read_text().splitlines(),delimiter='\t')}
for f in sorted(wanted_files):
    q=sources/f
    rd=q.read_bytes()
    assert hashlib.sha256(rd).hexdigest()==pins[f]['sha256']
    entries=list(re.finditer(r'def (Early29A\w+Keys)\s*:\s*List Nat := \[(.*?)\]\s*theorem (Early29A\w+Proof)\s*:\s*Batch \1 := by\s*split_batch_proof "(.*?)"',rd.decode(),re.S))
    for tag,keys,nm,body in (e.groups() for e in entries):
        if not any(r['originalArchive']==f and r['originalProof']==nm for r in want.values()):continue
        nodes=[]; found=[]
        for l in body.strip().splitlines():
            t=tuple(map(int,l.split()))
            if t[0]==7:
                abc=t[1:4]
                if abc in want:
                    r=want[abc]
                    assert (r['originalArchive'],r['originalProof'],int(r['originalNode']))==(f,nm,t[4])
                    found.append((abc,t[4]))
            else:nodes.append(t)
        def typify(i,seen):
            if i in seen:return seen[i]
            t=nodes[i]; f,*p=t
            if f in range(4):k=base_ty[f]; dep=()
            elif f in (4,5):
                x,y,z,R,u,v,w,j=p
                d=typify(j,seen)
                assert d==(x,y,z,R,u,v,w)
                k=(y,x,z,R,v,u,w) if f==4 else (x,z,y,R,u,w,v)
                dep=(d,)
            else:
                assert f==6
                x,y,z,h,R,S,u,p,v,q,w,j,n=p
                d=typify(j,seen);e=typify(n,seen)
                assert d==(x,y,z,R,u,v,w+S) and e==(x,y,h,S,p,q,w+R)
                dep=(d,e);k=(x,y,z+h,R+S,u+p,v+q,w)
            seen[i]=k
            raw_keys.setdefault(k,(t,dep))
            return k
        seen={}
        for (a,b,c),i in found:
            k=typify(i,seen)
            r=(a*b*c+a+b+c-3)//(a+b+c-2)
            assert k==(a,b,c,r,0,0,0)
            assert (a,b,c) not in selected
            selected[a,b,c]=k
assert set(want)==set(selected)
def sort_key(k):return k
flat=[];ix={};cur=set()
def visit(k):
    if k in ix:return ix[k]
    assert k not in cur
    cur.add(k)
    t,d=raw_keys[k]
    js=tuple(visit(sub) for sub in d)
    if t[0] in (4,5):t=(*t[:8],*js)
    if t[0]==6:t=(*t[:12],*js)
    ix[k]=len(flat);flat.append(t);cur.remove(k)
    return ix[k]
keys=[];ends=[]
for abc,k in sorted(selected.items()):
    a,b,c=abc
    ends.append((7,a,b,c,visit(k)))
    keys.append(a+32*b+4096*c)
assert not cur and len(set(keys))==len(keys)==125
print('THIRD_WING: archived roots',len(ends),'selected source modules',len(wanted_files),'shared nodes',len(flat),
      'original per-root nodes',sum(int(r['reachableNodes']) for r in want.values()),file=sys.stderr)
print('''import SplitBatch27

/-! Exactly the older Wing AOP roots in the literal third-gap negative
remainder, excluding all four previously rechecked joint fixtures.
A subproof is reused only when all seven Route indices agree.
The generic Lean split checker rechecks the result, not the Python script. -/
namespace RectangularH3.EarlyTransport46
open SplitBatch27

set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
''')
print(f'def wingAOPKeys110 : List Nat := {keys[::-1]}\n')
print('theorem wingAOPArchive110 : Batch wingAOPKeys110 := by\n  split_batch_proof "')
for t in flat+ends: print(' '.join(map(str,t)))
print('''"

#print axioms wingAOPArchive110
end RectangularH3.EarlyTransport46''')
