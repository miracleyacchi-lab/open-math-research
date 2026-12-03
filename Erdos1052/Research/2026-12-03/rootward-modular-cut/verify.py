"""Independent checks: expand formal multiaffine polynomials, use a sieve."""
import json
from math import prod,isqrt
from random import Random
from itertools import product

def mul(A,B):
    C={}
    for i,a in A.items():
        for j,b in B.items():
            assert not i&j
            C[i|j]=C.get(i|j,0)+a*b
    return {i:a for i,a in C.items() if a}

def polynomial(roots,nodes):
    idx={k:i for i,k in enumerate(nodes)}
    def go(p):
        P={1<<idx[p]:1}
        for child in nodes[p][2]:P=mul(P,go(child))
        P[0]=P.get(0,0)-1
        return P
    P={0:1}
    for p in roots:P=mul(P,go(p))
    return P,idx

def evaluate(P,idx,nodes,cut):
    weights=[0]*len(idx); mask=0
    for p,i in idx.items():
        h,t,_=nodes[p];weights[i]=2**h*5**t
        if p in cut:mask|=1<<i
    total=0
    for bits,c in P.items():
        if bits&mask:continue
        x=c
        while bits:
            bit=bits&-bits;bits-=bit;x*=weights[bit.bit_length()-1]
        total+=x
    return total

def v(n,b):
    assert n
    k=0
    while n%b==0:k+=1;n//=b
    return k

# Independently generate prime factors for small exact sources.
sieve=bytearray(b'\x01')*100001;sieve[:2]=b'\x00\x00'
for p in range(2,isqrt(len(sieve)-1)+1):
    if sieve[p]:sieve[p*p::p]=b'\x00'*(((len(sieve)-1-p*p)//p)+1)
primes=[p for p,x in enumerate(sieve) if x]
def fact(n):
    out=[]
    for p in primes:
        if p*p>n:break
        while n%p==0:out.append(p);n//=p
    if n>1:
        assert n<=primes[-1]**2 # sufficient divisor coverage
        out.append(n)
    return out

def source(b,E):
    s=b**E+1;roots=[p for p in fact(s) if p not in (2,5)];nodes={};queue=roots[:];bad=False
    while queue:
        p=queue.pop()
        if p in nodes:bad=True;break
        f=fact(p+1);ch=tuple(x for x in f if x not in (2,5));nodes[p]=(f.count(2),f.count(5),ch);queue.extend(ch)
    return None if bad else (tuple(roots),nodes)

def main():
    out={'source_checks':{'binary':0,'five':0},'threshold_checks':{'binary':0,'five':0},'polynomial_congruences':0,'anchor_checks':0,'arbitrary_cut_checks':0,'sorted_h_bound_controls':0,'inverse_checks':[]}
    for b,es in [(2,range(1,33)),(5,range(1,15))]:
        for E in es:
            c=source(b,E)
            if c is None:continue
            roots,nodes=c; C=5**v(b**E+1,5) if b==2 else 2; axis=0 if b==2 else 1
            if b==2 and C==1:
                parents=[p for p,n in nodes.items() if 3 in n[2]]
                if 3 not in roots and not(len(parents)==1 and parents[0] in roots and nodes[parents[0]][0]==1):continue
            P,idx=polynomial(roots,nodes);full=evaluate(P,idx,nodes,set());assert C*full==b**E+1
            key='binary' if b==2 else 'five';out['source_checks'][key]+=1
            for H in sorted({n[axis] for n in nodes.values()}):
                if H<(3 if b==2 else 1) or H>E:continue
                eligible=[p for p,n in nodes.items() if n[axis]>=H]
                for bits in range(1<<len(eligible)):
                    cut={p for j,p in enumerate(eligible) if bits>>j&1}
                    z=evaluate(P,idx,nodes,cut);r=C*z-1
                    assert r and r%(b**H)==0
                    assert abs(r)>=b**H
                    out['arbitrary_cut_checks']+=1
                out['threshold_checks'][key]+=1
            low=3 if b==2 else 1
            if len(nodes)<=6 and sum(n[axis]>=low for n in nodes.values())<=3 and all(n[axis]<=E for n in nodes.values()):
                order=tuple(nodes); high=tuple(p for p in order if nodes[p][axis]>=low)
                start={p:n[axis] for p,n in nodes.items() if n[axis]<low}
                todo=[(start,high,low)];calls=leaves=0;found=False
                while todo:
                    fixed,unknown,lo=todo.pop();calls+=1
                    modified={p:tuple(fixed.get(p,n[axis]) if j==axis else n[j] for j in range(3)) for p,n in nodes.items()}
                    z=evaluate(P,idx,modified,set(unknown));res=C*z-1
                    if not unknown:
                        leaves+=1
                        if res==b**E and all(fixed[p]==nodes[p][axis] for p in nodes):found=True
                        continue
                    assert res
                    hi=v(res,b)
                    for m in range(lo,hi+1):
                        for mask in range(1,1<<len(unknown)):
                            chosen={p:m for i,p in enumerate(unknown) if mask>>i&1}
                            rest=tuple(p for p in unknown if p not in chosen)
                            todo.append((fixed|chosen,rest,m+1))
                assert found
                out['inverse_checks'].append([b,E,len(nodes),calls,leaves])
            if b==2:
                X=v(b**E+1,5)+sum(n[1] for n in nodes.values());hh=sorted(n[0] for n in nodes.values())
                if X>=1 and sum(hh)<=E:
                    Hprev=0
                    for j,h in enumerate(hh,1):
                        assert h<=Hprev+j+3*X;Hprev+=h;out['sorted_h_bound_controls']+=1
                    assert Hprev<=(3*X+2)*2**len(hh)-3*X-len(hh)-2
    # Exhaustively check formal forests on 4 vertices, 3 smooth multiplier choices.
    # Node i has a parent j>i or none. All possible masks are tested at one threshold per base.
    n=4
    for par in product(*(tuple(range(i+1,n))+(-1,) for i in range(n))):
        roots=tuple(i for i,p in enumerate(par) if p==-1)
        for vals in product(((1,0),(2,1),(4,2)),repeat=n):
            nodes={i:(*vals[i],tuple(j for j,p in enumerate(par) if p==i)) for i in range(n)}
            P,idx=polynomial(roots,nodes);full=evaluate(P,idx,nodes,set())
            for b,H,axis in [(2,3,0),(5,2,1)]:
                elig=[p for p,z in nodes.items() if z[axis]>=H]
                for bits in range(1<<len(elig)):
                    cut={p for j,p in enumerate(elig) if bits>>j&1}
                    z=evaluate(P,idx,nodes,cut)
                    assert (full-z)%(b**H)==0
                    out['polynomial_congruences']+=1
            # Explicit anchor: root with multiplier 2 and a child whose value is 3.
            anchored=nodes|{n:(2,0,()),n+1:(1,0,(n,))};roots2=roots+(n+1,)
            P2,i2=polynomial(roots2,anchored);cut={p for p,z in nodes.items() if z[0]>=3}
            z=evaluate(P2,i2,anchored,cut);assert abs(z)>=5 # anchored root has value 5; other roots odd/nonzero
            out['anchor_checks']+=1
    primary=json.load(open('verification.json'))
    assert out['source_checks']==primary['source_checks']
    assert out['threshold_checks']==primary['threshold_checks']
    assert out['inverse_checks']==primary['inverse_checks']
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__':main()
