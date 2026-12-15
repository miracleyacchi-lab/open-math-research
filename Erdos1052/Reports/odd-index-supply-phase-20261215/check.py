from itertools import product
from random import Random
from math import gcd, isqrt

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def orbit(q,x):
    a=[x]
    y=(2*x-1)%q
    while y!=x:
        a.append(y)
        y=(2*y-1)%q
    return a

def ct(q,x):
    return int(x==0),int(x==q-1)

def edge(q,s,cap,cycles=1):
    x,u,v=s
    a=orbit(q,x)
    for j in range(len(a)*cycles):
        if j:
            z,w=ct(q,a[j%len(a)])
            u+=z; v+=w
        if u>cap[0] or v>cap[1]: break
        yield a[j%len(a)],u,v

def states(q,node,cap,cycles=1):
    c,cs=node
    if c is None:
        x=cs%q
        u,v=ct(q,x)
        return {(x,u,v)} if u<=cap[0] and v<=cap[1] else set()
    S={(1,0,0)}
    for child in cs:
        E={r for s in states(q,child,cap,cycles) for r in edge(q,s,cap,cycles)}
        S={(x*y%q,u+a,v+b) for x,u,v in S for y,a,b in E if u+a<=cap[0] and v+b<=cap[1]}
    out=set()
    for x,u,v in S:
        x=(2*c*x-1)%q
        a,b=ct(q,x)
        if u+a<=cap[0] and v+b<=cap[1]:
            out.add((x,u+a,v+b))
    return out

def safe(q,a):
    p=[]
    for x in a:
        if x in (0,q-1): break
        p.append(x)
    return p

def pairs(q,a,b):
    B=set(b)
    return sum(x!=0 and pow(x,-1,q) in B for x in a)

ps=[q for q in range(7,100) if prime(q)]
n=0
for q in ps:
    for x in range(q):
        a=orbit(q,x)
        assert all(y==(1+pow(2,j,q)*(x-1))%q for j,y in enumerate(a))
        for cap in product(range(2),repeat=2):
            for u,v in product(range(2),repeat=2):
                short=list(edge(q,(x,u,v),cap))
                long=list(edge(q,(x,u,v),cap,3))
                assert all(any(x==y and a<=u and b<=v for y,a,b in short) for x,u,v in long)
                n+=1
print('phase domination:',n)
r=Random(1052)
n=0
def gen(q,d):
    if d==0 or r.randrange(3)==0: return None,r.randrange(q)
    return r.randrange(1,q),tuple(gen(q,d-1) for _ in range(r.randrange(4)))
for q in (7,11,13,17,19):
    for i in range(100):
        tree=gen(q,3)
        for cap in product(range(2),repeat=2):
            S=states(q,tree,cap); L=states(q,tree,cap,3)
            assert S<=L
            assert all(any(x==y and a<=u and b<=v for y,a,b in S) for x,u,v in L)
            assert {x for x,*_ in S}=={x for x,*_ in L}
            n+=1
print('arbitrary skeleton domination checks:',n)
n=0
for q in ps:
    for k in range(2,30):
        for x in range(2,q-1):
            if pow(x,k,q)==1:
                assert gcd(k,q-1)>=3
            n+=1
print('equal-phase symbolic controls:',n)
for q,x,y,T1,T2,l1,l2,np in [(167,103,61,83,83,14,6,41),(653,103,73,652,652,5,89,651),(1187,103,61,1186,1186,7,20,1185),(3881,73,61,388,388,28,388,22)]:
    assert prime(q) and q%3==2 and prime(x) and prime(y)
    a,b=orbit(q,x),orbit(q,y)
    A,B=safe(q,a),safe(q,b)
    assert (len(a),len(b),len(A),len(B),pairs(q,a,b),pairs(q,A,B))==(T1,T2,l1,l2,np,0)
    tree=(1,((None,x),(None,y)))
    assert not any(z==1 for z,*_ in states(q,tree,(0,0)))
    print('guarded pair',q,x,y,'periods',T1,T2,'prefixes',l1,l2,'plain pairs',np,'guarded pairs',0)
for L in range(1,15):
    N=(L+1)**2-1
    assert 10**L < 2**(4*L)
    Z=400
    B={q for q in range(2,Z+1) if prime(q) and any((pow(2,u,q)*pow(5,w,q)-1)%q==0 for u,w in product(range(L+1),repeat=2) if u or w)}
    assert len(B)<=4*L*N
assert 14**2*30**12*3**9*14**2 < (10**14)**2
print('sparse exception counting and conservative Matveev coefficient controls passed')
print('PASS: finite arithmetic regression only, not a proof of H2 or absolute boundedness')
