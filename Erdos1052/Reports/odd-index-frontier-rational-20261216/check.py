from fractions import Fraction
from random import Random
from math import prod
rng=Random(1052)
def vp(x,p):
    n=0
    while x%p==0:
        n+=1;x//=p
    return n

def gen(depth):
    k=rng.randrange(4) if depth else 0
    h=rng.randrange(1,5);w=rng.randrange(3)
    if k==0 and 2**h*5**w<8:h=3
    if k==1 and h==1 and w==0:h=3
    return h,w,tuple(gen(depth-1) for _ in range(k)),rng.randrange(4)

def annotate(t,nodes,ats):
    h,w,cs,k=t
    cs=[annotate(c,nodes,ats) for c in cs]
    D0=2**h*5**w*prod(nodes[c]['D1'] for c in cs)
    D1=2**k*D0
    n=len(nodes)
    d=D0 if not k else D0//2
    nodes.append(dict(h=h,w=w,children=cs,k=k,D0=D0,D1=D1,d=d))
    ats.append((d,-1,n))
    if k:ats.append((D1,1,n))
    for c in cs:assert d>=2*nodes[c]['D1']
    if k:assert D1>=4*d
    return n

def partial(n,nodes,enabled):
    t=nodes[n];f=prod((partial(c,nodes,enabled) for c in t['children']),start=Fraction(1))
    if (n,-1) in enabled:f-=Fraction(1,t['d'])
    if (n,1) in enabled:f+=Fraction(1,t['D1'])
    assert 0<f<=1
    return f

def direct(t):
    h,w,cs,k=t; C=[direct(c) for c in cs]
    return 2**k*(2**h*5**w*prod(p for p,d in C)-2)+1,2**k*2**h*5**w*prod(d for p,d in C)

def setleaves(n,ns):
    return {n} if not ns[n]['children'] else set().union(*(setleaves(c,ns) for c in ns[n]['children']))

def posdesc(n,ns):
    C=set().union(*(posdesc(c,ns) for c in ns[n]['children']))
    return C if C else ({n} if ns[n]['w'] else set())

nf=nsum=ncharges=0
for _ in range(430):
    forest=[gen(3) for _ in range(rng.randrange(5))]
    nodes=[];ats=[];roots=[annotate(t,nodes,ats) for t in forest]
    target=prod((Fraction(p,d) for p,d in map(direct,forest)),start=Fraction(1))
    r=sum(len(setleaves(n,nodes)) for n in roots)
    Pfull=prod(nodes[n]['D1'] for n in roots)
    active={};enabled=set();weights={};charges=0
    ats.sort()
    f=Fraction(1)
    for i,(d,sgn,n) in enumerate(ats):
        if sgn==-1:
            for c in nodes[n]['children']:
                assert active.pop(c)==nodes[c]['D1']
            if nodes[n]['w']:
                leaf=min(posdesc(n,nodes))
                weights[leaf]=weights.get(leaf,0)+nodes[n]['w']
                charges+=1
        else:
            assert active.pop(n)==nodes[n]['d']
        active[n]=d;enabled.add((n,sgn))
        fnew=prod((partial(z,nodes,enabled) for z in roots),start=Fraction(1))
        assert fnew==prod((partial(z,nodes,enabled) for z in active),start=Fraction(1))
        A=prod(active.values())
        assert Pfull%A==0 and A%fnew.denominator==0
        assert len(active)<=r
        assert abs(fnew-f)<=Fraction(1,d)
        assert sum(weights.values())==vp(A,5)
        for n1,d1 in active.items():
            assert sum(weights.get(v,0) for v in posdesc(n1,nodes))==vp(d1,5)
        if i+1<len(ats):
            nex=ats[i+1][0]
            assert sum((Fraction(1,v[0]) for v in ats[i+1:]),start=Fraction(0))<=Fraction(2*r,nex)
        f=fnew;nsum+=1
    assert f==target and charges==sum(n['w']>0 for n in nodes)
    nf+=1;ncharges+=charges
print('frontier forests:',nf,'atom updates:',nsum,'positive five-axis events:',ncharges)

# Recurrence sorted domination for all types of simulated merges/births.
nb=0
for R in range(1,15):
    for _ in range(100):
        B=rng.randrange(1,20)
        xs=[];t=[B];old=[0]*R
        for j in range(60):
            if xs and (len(xs)==R or rng.randrange(2)):
                ids=rng.sample(range(len(xs)),rng.randrange(1,len(xs)+1))
            else:ids=[]
            new=rng.randrange(B+sum(xs)+1)
            xs=[a for i,a in enumerate(xs) if i not in ids]+[new]
            assert len(xs)<=R
            old=[B+sum(old)]+old[:R-1]
            sortedx=sorted(xs+[0]*(R-len(xs)),reverse=True)
            assert all(x<=y for x,y in zip(sortedx,old))
            assert sum(xs)<= B*(2**(j+1)-1)
            nb+=1
print('arbitrary frontier recurrence updates:',nb)

# Cancellation of the cross-axis using exact rational tests.
nc=0
for X in range(3,50):
    Y=(5**X).bit_length()-1
    for _ in range(20):
        W=rng.randrange(X+1);H=rng.randrange(200)
        f=Fraction(rng.randrange(1,2**min(H,8)*5**min(W,3)+1),2**H*5**W)
        s=Fraction(3*5**X,2**(Y+2))
        g=s*f
        assert vp(g.denominator,5)==0
        assert (2**(Y+2+H))%g.denominator==0
        H=rng.randrange(Y-5);W=rng.randrange(200)
        f=Fraction(rng.randrange(1,2**min(H,8)*5**min(W,3)+1),2**H*5**W)
        s=Fraction(313*2**(Y-5),5**(X+1))
        g=s*f
        assert vp(g.denominator,2)==0
        assert (5**(X+1+W))%g.denominator==0
        nc+=2
print('own-axis denominator cancellations:',nc)
print('PASS: exact finite regressions, not absolute X boundedness')
