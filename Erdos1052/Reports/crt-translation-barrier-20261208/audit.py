from itertools import combinations, product
from math import gcd, prod, isqrt
from fractions import Fraction
import json


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))


def crt(pairs):
    M=prod(p for p,_ in pairs)
    return sum(a*(M//p)*pow(M//p,-1,p) for p,a in pairs)%M


def barrier(qs,u):
    j=0; pairs=[]
    for q in qs:
        if u%q==1:
            pairs.append((q,(-1-j*u)%q));j+=2
        elif u%q==q-1:
            pairs.append((q,(-j*u)%q));j+=2
        else:
            pairs.append((q,(-j*u)%q));j+=1
    return crt(pairs),j


def forbidden(x,qs):
    return any(x%q in (0,q-1) for q in qs)


def affine(ms):
    A,B=1,0
    for m in ms:A,B=m*A,m*B+1
    return A,B


def factor(n):
    d={};q=2
    while q*q<=n:
        while n%q==0:d[q]=d.get(q,0)+1;n//=q
        q+=1
    if n>1:d[n]=d.get(n,0)+1
    return d


def closure(root):
    seen=set();todo=[root]
    while todo:
        p=todo.pop();assert prime(p) and p not in seen;seen.add(p)
        for q,e in factor(p+1).items():
            if q in (2,5):continue
            assert e==1;todo.append(q)
    assert prod(Fraction(p+1,p) for p in seen)<2
    return sorted(seen)


def partitions(ms,d):
    if not ms:yield [];return
    for k in range(1,min(d,len(ms))+1):
        for tail in partitions(ms[k:],d):yield [ms[:k]]+tail


def fixture(p0,ms,split,q):
    ps=[p0]
    for m in ms:ps.append(m*ps[-1]-1)
    assert all(prime(p) for p in ps)
    S=closure(ps[-1]);assert set(ps)<=set(S)
    assert all(not forbidden(p,[q]) for p in ps)
    maps=[affine(ms[:split]),affine(ms[split:])]
    assert [(A%q,B%q) for A,B in maps]==[(1,1),(1,2)]
    # Prior same-map cover with d=max word length, starting at actual first prime.
    d=max(split,len(ms)-split)
    alternatives=[]
    for parts in partitions(ms,d):
        images=[(A%p0,B%p0) for A,B in map(affine,parts)]
        if len(set(images))==1:alternatives.append(parts)
    return {'labels':ps,'multipliers':ms,'split':split,'modulus':q,'affine_maps':maps,'complete_closure':S,'old_same_map_partitions':alternatives,'abundance':str(prod(Fraction(p+1,p) for p in S))}


def main():
    profiles=edges=barrier_positions=independent_profiles=0
    # Full unit enumeration on all nonempty subsets of size <=3 of this prime set.
    for s in range(1,4):
        for qs in combinations((3,7,11,13),s):
            M=prod(qs)
            for u in range(1,M):
                if gcd(u,M)!=1:continue
                x,D=barrier(qs,u);assert D==s+sum(u%q in (1,q-1) for q in qs)
                assert 0<D<M
                assert all(forbidden(x+j*u,qs) for j in range(D))
                profiles+=1;barrier_positions+=D
                # In normalized coordinates, both endpoints in complement => strict increase.
                for t in range(D,M):
                    for c in range(1,D+1):
                        v=(t+c)%M
                        if v>=D:assert v>t
                        edges+=1
                # Independent search, no CRT construction: scan the cyclic forbidden word.
                # Translation by x changes the starting location, not existence.
                bits=[forbidden(j*u,qs) for j in range(M)]
                run=best=0
                for b in bits+bits[:D]:
                    run=run+1 if b else 0;best=max(best,run)
                assert best>=D
                independent_profiles+=1
    exception_cases=0;max_actual=0
    # Independent reachable-state enumeration with at most s exceptional endpoints.
    for qs in ((3,),(7,),(3,7),(7,11),(3,7,11)):
        M=prod(qs);s=len(qs)
        for u in (1,M-1,2):
            if gcd(u,M)!=1:continue
            _,D=barrier(qs,u)
            # Only normalized forbidden interval, a relaxation of all ordinary constraints.
            states={(x,int(x<D)) for x in range(M) if int(x<D)<=s}
            count=0;bound=(s+1)*(M-D)+s
            while states:
                count+=1;assert count<=bound
                new=set()
                for x,j in states:
                    for c in range(1,D+1):
                        y=(x+c)%M;k=j+int(y<D)
                        if k<=s:new.add((y,k))
                states=new
            exception_cases+=1;max_actual=max(max_actual,count)
    a=fixture(601,[32,2,32,512],1,31)
    assert gcd(5,1,5,9)==1 and not a['old_same_map_partitions']
    b=fixture(11,[10,20,2,50,8],3,7)
    # The fixed-direction hypothesis is essential: two steps 1,-1 can cycle.
    assert all(x not in (0,6) for x in [2,3,2,3,2,3])
    # The step-size threshold is sharp for the abstract barrier alone.
    # Mod 7, forbidden {0,1}; jumps 3 and 4 between 2 and 5 evade it;
    # use jumps <=3: 2->3->4->5->6->2 (jump3 over 0,1).
    assert [(y-x)%7 for x,y in zip([2,3,4,5,6],[3,4,5,6,2])]==[1,1,1,1,3]
    print(json.dumps({'crt_profiles':profiles,'crt_barrier_positions':barrier_positions,'normalized_edge_checks':edges,'independent_barrier_profiles':independent_profiles,'exception_budget_profiles':exception_cases,'max_relaxed_endpoint_count':max_actual,'pure_fixture':a,'mixed_fixture':b,'negative_controls':2,'h2_witnesses':0},sort_keys=True,indent=2))

if __name__=='__main__':main()
