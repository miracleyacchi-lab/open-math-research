from fractions import Fraction as F
from itertools import combinations
from math import prod,gcd
# Genuine prime labels with formal closed forest; not a unitary perfect number.
P=(3,7,13,19,31,61,151,43)
children={3:(),7:(),13:(7,),19:(),31:(),61:(31,),151:(19,),43:()}
def val(n,r):
    k=0
    while n%r==0:n//=r;k+=1
    return k
cnt=0
for has3 in (False,True):
    pool=[p for p in P if p!=3 or has3]
    for mask in range(1,1<<len(pool)):
        C={p for i,p in enumerate(pool) if mask>>i&1}
        if (3 in C)!=has3 or any(not set(children[p])<=C for p in C):continue
        H={r:sum(val(p+1,r) for p in C) for r in (2,5,11)}
        if H[2]<2 or not H[5] or not H[11]:continue
        D=prod(C-set(q for p in C for q in children[p]));M=prod(r**h for r,h in H.items())
        assert F(M,D)==prod(F(p+1,p) for p in C)
        E=D-M//2
        if E<=0:continue
        assert gcd(E,110)==1
        assert E%3==((1-(-1)**(len(C)+1)) if not has3 else -(-1)**len(C))%3
        if not has3 or len(C)%2==0:
            v=E;divs=[];d=2
            while d*d<=v:
                while v%d==0:divs.append(d);v//=d
                d+=1
            if v>1:divs.append(v)
            assert any(r not in P and r not in (2,5,11) for r in divs)
        cnt+=1
print('closed-prefix controls',cnt)
# Test exact interval construction (Q=3, smaller sieve for test only).
B=8;k=2*B+1;alpha=F(1,B-1)
ps=[2**(9+2*i)-1 for i in range(k)]
st=[(F(0),1) for _ in ps]
def bounds(p,s):
    x,M=s
    return F(p+1)/(p-x-alpha/M), F(p+1)/(p-x-F(1,M))
def children_state(s):
    x,M=s
    return [(x+F(1,M*m),M*m) for m in (B,2)]
def ratio(p,s):
    l,u=bounds(p,s);return u/l
# Greedily prebalance using exact ratios: log widths order equals ratio order.
delta=min(ratio(p,s) for p,s in zip(ps,st));pre=0
for i,p in enumerate(ps):
    while ratio(p,st[i])>delta:st[i]=children_state(st[i])[1];pre+=1
def overall(states):
    b=[bounds(p,s) for p,s in zip(ps,states)]
    return prod(x[0] for x in b),prod(x[1] for x in b)
l,u=overall(st);target=(l+u)/2
for step in range(100):
    i=max(range(k),key=lambda j:ratio(ps[j],st[j]))
    choices=[]
    for child in children_state(st[i]):
        temp=st.copy();temp[i]=child;choices.append((overall(temp),temp))
    assert choices[0][0][1]>=choices[1][0][0]
    assert choices[0][0][0]==l and choices[1][0][1]==u
    for (ll,uu),temp in choices:
        if ll<=target<=uu:st=temp;l,u=ll,uu;break
    else:raise AssertionError('lost target')
print('exact interval prebalance',pre,'target-preserving steps',step+1)
# General moduli and distinct normalized start intervals.
for Q,L in [(15,4),(105,12),(315,12)]:
    assert pow(2,L,Q)==1
    for h in [1+L,1+2*L,1+3*L]:
        p=2**h-1
        for m in [2,2**(L+1)]*4:
            assert p%Q==1 and (p+1)%Q==2;p=m*p-1
print('finite sieve controls passed')
