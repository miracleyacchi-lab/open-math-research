"""Check exact elementary row operations and the full reported kernel basis.
This checker does not on its own bind input matrices to a Lean tangent."""
from hashlib import sha256
from pathlib import Path
from sys import argv
from collections import Counter
P=1009
f=Path(argv[1])
lines=iter(f.read_text().splitlines())
count=Counter(); windows=[]; event=next(lines).split()
while event[0]!='PASS':
    if event[0]=='window':
        windows.append(tuple(map(int,event[1:])))
        event=next(lines).split()
    assert event[0]=='kernel'
    stage,label=event[1],int(event[2])
    count[stage]+=1
    a=next(lines).split()
    assert a[:2]==['mat','input']
    m,n=map(int,a[2:4]); initial=list(map(int,a[4:]))
    assert len(initial)==m*n and all(0<=x<P for x in initial)
    A=[initial[i*n:(i+1)*n] for i in range(m)]
    piv=[]; free=[]; event=next(lines).split()
    for j in range(n):
        b=len(piv)
        i=next((i for i in range(b,m) if A[i][j]),None)
        if i is None:
            free.append(j)
            continue
        inv=pow(A[i][j],-1,P)
        assert event==['pivot',str(b),str(j),str(i),str(inv)]
        event=next(lines).split()
        A[b],A[i]=A[i],A[b]
        A[b]=[inv*x%P for x in A[b]]
        for h in range(b+1,m):
            q=A[h][j]
            if not q: continue
            assert event==['elim',str(b),str(j),str(h),str(q)]
            event=next(lines).split()
            A[h]=[(x-q*y)%P for x,y in zip(A[h],A[b])]
        piv.append(j)
    assert event[:2]==['mat','basis']
    assert list(map(int,event[2:4]))==[n,len(free)]
    N=[[int(j==f) for f in free] for j in range(n)]
    for i,j in reversed(list(enumerate(piv))):
        N[j]=[-sum(A[i][t]*N[t][f] for t in range(j+1,n))%P for f in range(len(free))]
    assert list(map(int,event[4:]))==[x for row in N for x in row]
    if stage=='pairs': assert len(free)==34
    if stage=='slice': assert len(free)==10
    if stage=='window' and label==39: assert not free
    event=next(lines).split()
assert count=={'pairs':1,'slice':95,'window':40}
assert windows[0]==(0,0,0,3,2,0,30)
assert windows[-1]==(39,93,94,95,95,4,14)
assert max(x[-1] for x in windows)==32
print('PASS 136 exact kernel bases; 40 windows; final kernel has zero columns')
print('trace SHA-256',sha256(f.read_bytes()).hexdigest())
