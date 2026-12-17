"""Regenerate exact three-root Wing source using only archived split DAGs.
Input: Early29Reg19.lean, Early29Reg20.lean, Early29Reg24.lean obtained
from SHA-pinned Wave41/Sources/SOURCE_INDEX.tsv. Output on stdout."""
import re,sys
from pathlib import Path
want=[(19,22,42),(20,20,41),(24,24,49)]
nodes=[];keys=[]
for a,b,c in want:
    text=(Path(sys.argv[1])/f'Early29Reg{a}.lean').read_text()
    body=re.search(rf'theorem Early29A{a}M0Proof\s*:\s*Batch Early29A{a}M0Keys := by\s*split_batch_proof "(.*?)"',text,re.S).group(1)
    n=[];r0=[]
    for l in body.strip().splitlines():
        t=tuple(map(int,l.split()))
        if t[0]!=7:n.append(t)
        elif t[1:4]==(a,b,c):r0.append(t[4])
    assert len(r0)==1
    reach=set()
    def visit(j):
        if j in reach:return
        reach.add(j)
        t=n[j]
        if t[0] in (4,5):visit(t[8])
        elif t[0]==6:visit(t[12]);visit(t[13])
        else:assert 0<=t[0]<=3
    visit(r0[0])
    start=sum(t[0]!=7 for t in nodes)
    jmap={j:start+i for i,j in enumerate(sorted(reach))}
    for j in sorted(reach):
       t=n[j]
       if t[0] in (4,5):t=(*t[:8],jmap[t[8]])
       elif t[0]==6:t=(*t[:12],jmap[t[12]],jmap[t[13]])
       nodes.append(t)
    nodes.append((7,a,b,c,jmap[r0[0]]))
    keys.append(a+32*b+4096*c)
assert len(nodes)==1476
L=['import SplitBatch27','','namespace RectangularH3.EarlyTransport46','open SplitBatch27',
   'set_option maxHeartbeats 30000000','set_option maxRecDepth 16384','',
   f'def wingThirdKeys1081 : List Nat := {keys[::-1]}','',
   'theorem wingThirdArchive1081 : Batch wingThirdKeys1081 := by','  split_batch_proof "']
L.extend(' '.join(map(str,t)) for t in nodes)
L.extend(['"','','#print axioms wingThirdArchive1081','end RectangularH3.EarlyTransport46',''])
sys.stdout.write('\n'.join(L))
