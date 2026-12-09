from fractions import Fraction as F
from math import prod, isqrt
import json

def fac(n):
    d=2; a={}
    while d*d<=n:
        while n%d==0: a[d]=a.get(d,0)+1; n//=d
        d=3 if d==2 else d+2
    if n>1:a[n]=a.get(n,0)+1
    return a

def prime(n):return n>1 and len(fac(n))==1 and next(iter(fac(n).values()))==1

def ordinary(n):return {p:k for p,k in fac(n).items() if p not in (2,5)}
def order(b,p):
    x=b%p; j=1
    while x!=1:x=x*b%p;j+=1
    return j

def tau_odd(n):return prod(k+1 for p,k in fac(n).items() if p!=2)
def closure(a,e):
    src=[(2,a),(5,e)]; supplies={}; todo=[]; children={}
    def add(n,owner):
        for p,k in ordinary(n).items():
            if k!=1 or p in supplies:raise ValueError('duplicate')
            supplies[p]=owner;todo.append(p)
    for b,n in src:add(b**n+1,(b,n))
    while todo:
        p=todo.pop();children[p]=list(ordinary(p+1));add(p+1,p)
    return supplies,children

def audit(a,e):
    supplies,children=closure(a,e);P=set(supplies)
    h={p:fac(p+1)[2] for p in P};w={p:fac(p+1).get(5,0) for p in P}
    pure={p for p in P if len(children[p])==1 and w[p]==0}
    exceptional={p for p in P if children[p] and p not in pure}
    marked={}
    for p in exceptional:
        odd=(p+1)//2**h[p]
        for d in range(1,odd.bit_length()+1):
            if odd%(2**d+1)==0 and ordinary(odd)==ordinary(2**d+1):
                marked[p]=d;break
    tops=[p for p in P if not isinstance(supplies[p],int) or supplies[p] not in pure]
    paths=[]; events=set();special=0; groups=0;runs=0
    for top in tops:
        path=[top]
        while path[-1] in pure:path.append(children[path[-1]][0])
        path.reverse();s=path[0]
        assert all(path[i+1]==2**h[path[i+1]]*path[i]-1 for i in range(len(path)-1))
        pos=1
        while pos<len(path):
            start=path[pos-1];j=pos;H=h[path[pos]]
            while j<len(path) and h[path[j]]==H:j+=1
            assert j-pos<start
            assert path[j-1]<start*2**(H*start)
            runs+=1;pos=j
        if s in exceptional or (isinstance(supplies[top],int) and supplies[top] not in marked):
            events.add(('individual',s));special+=1
        else:
            if isinstance(supplies[top],int): b,N=2,marked[supplies[top]]
            else:b,N=supplies[top]
            d=order(b,top)//2
            assert pow(b,d,top)==top-1 and N%d==0 and N//d%2==1
            events.add(('order',b,d));groups+=1
        paths.extend(path)
    assert len(paths)==len(set(paths))==len(P) and set(paths)==P
    J=sum(1+len(children[p]) for p in exceptional-set(marked))
    L=J+len(marked)+tau_odd(a)+tau_odd(e)+sum(tau_odd(d) for d in marked.values())
    assert special<=J+len(marked) and len(events)<=L
    for p,d in marked.items():
        assert (p+1)%(2**d+1)==0 and set(children[p])==set(ordinary(2**d+1))
    return len(P),len(marked),len(events),runs,special,groups

counts={'admissible_local_closures':0,'ordinary_vertices':0,'marked_forks':0,'events':0,'constant_runs':0,'individual_paths':0,'order_paths':0,'actual_E':0,'rational_gap':0,'affine_return':0}
for a in range(1,31):
    for e in range(1,13):
        try:r=audit(a,e)
        except ValueError:continue
        counts['admissible_local_closures']+=1
        for k,v in zip(['ordinary_vertices','marked_forks','events','constant_runs','individual_paths','order_paths'],r):counts[k]+=v
        P=closure(a,e)[0]
        if (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P):counts['actual_E']+=1
for p in range(3,102,2):
    if not prime(p):continue
    for h in range(1,31):
        x=0
        for j in range(1,p+1):
            x=(2**h*x-1)%p
            if x==0:break
        assert x==0 and j<=p
        counts['affine_return']+=1
for D in range(1,101):
    for e in range(1,9):
        T=F(2*5**e,5**e+1)
        for N in (int(T*D),int(T*D)-1):
            if F(N,D)<T:
                assert T-F(N,D)>=F(1,5*D*D)
                counts['rational_gap']+=1
# Independent genuine local fork closures, NOT known E or H2 witnesses.
counts['derived_fork_fixtures']=0
counts['derived_fork_children']=0
for d,h in [(18,4),(22,4)]:
    p=2**h*(2**d+1)-1
    assert prime(p)
    seen={p}; todo=[p]
    while todo:
        v=todo.pop()
        for q,k in ordinary(v+1).items():
            assert k==1 and q not in seen
            seen.add(q);todo.append(q)
    for q in ordinary(p+1):
        j=order(2,q)//2
        assert d%j==0 and d//j%2==1
        counts['derived_fork_children']+=1
    counts['derived_fork_fixtures']+=1
# Fermat identities alone are not claims of admissibility.
for k in range(1,5):
    b=2**k;p=2**b+1
    assert p+1==2*(2**(b-1)+1)
# Synthetic fork  p=2*(2^7+1)-1=257, not admitted as an actual closure.
assert 257+1==2*(2**7+1)
# General rational-gap lemma: arbitrary integer A_i>=2; test without prime hypotheses.
from itertools import combinations_with_replacement
counts['moving_component_gap']=0
for k in range(5):
    c=8*max(1,k)
    for A in combinations_with_replacement([2,3,4,5,9,17,101,1009],k):
        T=F(2,1)/prod(F(x+1,x) for x in A)
        for D in range(1,25):
            N=(T.numerator*D-1)//T.denominator
            if N<=0:continue
            G=F(1,2**(k+1)*D*(c*D)**(2**k-1))
            assert F(N,D)<T and T-F(N,D)>=G
            counts['moving_component_gap']+=1
# Smooth-grid Rankin tail checked on finite truncated grids only; proof is analytic.
from itertools import product
counts['rankin_tail']=0
for Q in [(),(3,),(5,),(3,5),(3,7,11),(101,103,107)]:
    for m in range(2,12,2):
        M=2**m
        tail=F(0)
        for h in range(1,10):
            for W in product(range(6),repeat=len(Q)):
                L=2**h*prod(q**w for q,w in zip(Q,W))
                if L>M:tail+=F(2,L)
        assert tail<=F(2*3**(len(Q)+1),2**(m//2))
        counts['rankin_tail']+=1
print(json.dumps(counts,sort_keys=True));print('PASS')
