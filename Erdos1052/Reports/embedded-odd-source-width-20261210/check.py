#!/usr/bin/env python3
"""Exact regressions for embedded odd plus-source width allocation.
No test is a proof of UPN finiteness; see PROOF.md for all-size arguments.
"""
from math import isqrt, prod, gcd
from fractions import Fraction as F
from collections import Counter
import json

def sieve(n):
    s=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if s[p]==p:
            for q in range(p*p,n+1,p):
                if s[q]==q:s[q]=p
    return s
SP=sieve(2**20+1)

def fs(n):
    r={}
    if n<len(SP):
        while n>1:
            p=SP[n];r[p]=r.get(p,0)+1;n//=p
    else:
        p=2
        while p*p<=n:
            while n%p==0:r[p]=r.get(p,0)+1;n//=p
            p+=1 if p==2 else 2
        if n>1:r[n]=r.get(n,0)+1
    return r

def divs(n):
    a=[1]
    for p,e in fs(n).items():a=[t*p**j for t in a for j in range(e+1)]
    return sorted(a)

def mu(n):
    f=fs(n)
    return 0 if any(e>1 for e in f.values()) else (-1)**len(f)

def phi(n):return prod((p-1)*p**(e-1) for p,e in fs(n).items())

def order(p,q):
    t=q-1
    for l in fs(t):
        while t%l==0 and pow(p,t//l,q)==1:t//=l
    return t

def embedded(n):
    return [d for d in range(3,n.bit_length(),2) if n%((1<<d)+1)==0]

def packets(n):
    Q={}
    for d in divs(n):
        q=(1<<d)+1;den=prod(v for e,v in Q.items() if d%e==0)
        assert q%den==0;Q[d]=q//den
    return Q

# Only odd indices needed, including all possible embedded indices of local fixtures.
Q={d:packets(d)[d] for d in range(1,502,2)}

def normalization():
    c=Counter()
    for d in range(3,502,2):
        R=prod(fs(d));m=d//R;x=F(1,1<<m)
        f=F(Q[d],1<<phi(d));mob=prod((1+x**j)**mu(R//j) for j in divs(R))
        assert f==mob;c['mobius_normalizations']+=1
        if m==1:
            assert Q[d]%8==3;c['squarefree_mod8']+=1
        else:
            S=x**3/(1-x*x)
            assert x<=F(1,8) and m%2
            if mu(R)==1:
                assert 1<(1+x)*(1-S)<=f<=(1+x)/(1-S)<F(4,3)
                c['positive_sign']+=1
            else:
                assert F(1,2)<(1-S)/(1+x)<=f<=1/((1+x)*(1-S))<1
                assert (1+x)/(1-S)<1/(1-x)
                assert (1+x)*(1-S)>1/(1-2*x/3)
                c['negative_sign']+=1
    # Additional explicit large witness for k divisible by 5 (beyond local sieve).
    p=715827883
    assert p>=3 and all(p%q for q in range(2,isqrt(p)+1))
    assert (1<<31)+1==3*p and (p+1)%59==0 and (59+1)%3==0
    assert pow(2,5,31)==1
    c['explicit_31_collision']+=1
    # Independent exact order and squarefree-prime obstruction on small odd plus-sources.
    for n in range(3,42,2):
        if any(e!=1 for e in fs((1<<n)+1).values()):continue
        for d,q in packets(n).items():
            if d==1:continue
            for p in fs(q):
                assert order(2,p)==2*d
                assert p%8 in (1,3);c['primitive_root_orders']+=1
            if mu(d):
                assert any(p%8==3 for p in fs(q));c['squarefree_root_obstructions']+=1
    return c

# All valid local complete ordinary prime trees through cutoff. Two independent
# counts: recursively summed charged child widths, and explicit minimal sets.
def forest(S,B):
    D={};counts=Counter();max_I=0;maxw=0;multi=[];examples=[]
    for p in range(3,B+1,2):
        if SP[p]!=p or p in S:continue
        f=fs(p+1);kids=[q for q in f if q!=2 and q not in S]
        if any(f[q]!=1 or q not in D for q in kids):continue
        labels={p};marked=set();width=0;surplus=0;loss=0;cchild=0
        for q in kids:
            A,C,w,s,l=D[q]
            if labels&A:break
            labels|=A;marked|=C;width+=w;surplus+=s;loss+=l;cchild+=bool(w)
        else:
            own=bool(set(f)&S)
            if not marked and own:marked.add(p)
            width=max(width,int(own));assert width==len(marked)
            surplus+=max(0,cchild-1)
            assert surplus==max(0,width-1)
            I=embedded(p+1);direct=sum(bool(set(fs(Q[d]))&S) for d in I)
            # Verify the direct-factor-free packet witnesses, including actual
            # pairwise disjoint root sets in the child forest.
            used=set();nondirect=0
            for d in I:
                roots=set(fs(Q[d]))
                assert (p+1)%Q[d]==0
                if roots&S:continue
                assert roots<=set(kids) and not roots&used
                used|=roots
                assert any(D[q][2]>0 for q in roots)
                for q in roots:assert order(2,q)==2*d
                nondirect+=1
            assert nondirect==len(I)-direct and nondirect<=cchild
            loss+=max(0,nondirect-1)
            assert loss<=surplus
            D[p]=(labels,marked,width,surplus,loss)
            # Literal selected-edge path partition, preferring charged children.
            # A path containing a charged-subtree vertex must hit a minimal mark.
            chosen={}
            for v in labels:
                children=[q for q in fs(v+1) if q!=2 and q not in S]
                if children:
                    chosen[v]=max(children,key=lambda q:(bool(D[q][2]),q))
            selected_children=set(chosen.values());covered=set();charged_paths=0
            for top in labels-selected_children:
                path=[];v=top
                while True:
                    assert v not in covered
                    covered.add(v);path.append(v)
                    if v not in chosen:break
                    v=chosen[v]
                has=any(D[v][2] for v in path)
                assert sum(v in marked for v in path)==int(has)
                charged_paths+=has
            assert covered==labels and charged_paths==width
            counts['partition_checks']+=1
            counts['valid_trees']+=1
            counts['embedded_indices']+=len(I)
            counts['direct_indices']+=direct
            counts['charged_child_witnesses']+=nondirect
            if I:
                counts['embedded_vertices']+=1
                if len(examples)<5:examples.append([p,I,direct,cchild,width])
            if len(I)>1:
                counts['multi_index_vertices']+=1
                if len(multi)<5:multi.append([p,I,direct,cchild,width])
            max_I=max(max_I,len(I));maxw=max(maxw,width)
    out={'S':sorted(S),'cutoff':B,'counts':dict(sorted(counts.items())), 'max_I':max_I,'max_width':maxw,'examples':examples,'multi_examples':multi}
    if S=={5}:
        witnesses={}
        for p in range(7,B+1,2):
            if SP[p]!=p or (p in D and 3 not in D[p][0]):continue
            o=order(2,p)
            if o%2:continue
            d=o//2
            if d<7 or d%3!=1 or SP[d]!=d:continue
            k=order(2,d)
            if k%2==0:continue
            witnesses.setdefault(d,(k,p))
        # Independent verification by literal traversal of exact successors.
        def incompatible(p):
            seen={3};todo=[p]
            while todo:
                q=todo.pop()
                if q in seen:return True
                seen.add(q)
                for t,e in fs(q+1).items():
                    if t in (2,5):continue
                    if e!=1:return True
                    todo.append(t)
            return False
        for d,(k,p) in witnesses.items():
            assert pow(2,d,p)==p-1 and pow(2,k,d)==1 and incompatible(p)
        rows={}
        for d,(k,p) in sorted(witnesses.items()):rows.setdefault(k,[k,d,p])
        kept={}
        for k,r in sorted(rows.items()):
            if not any(k%e==0 for e in kept):kept[k]=r
        out['embedded_source_collision_sieve']={'forbidden_prime_divisors':len(witnesses),'bad_orders':len(rows), 'minimal_bad_orders':len(kept),'examples':list(kept.values())[:25],
         'excluded_small_prime_k':[k for k in range(3,101,2) if SP[k]==k and k in kept]}
    return out

def odd_k_restrictions():
    # Primitive divisor theorem used analytically, not inferred from this finite list.
    # Independently check each small explicit bad-prime obstruction by modular power.
    R={}
    for q in range(7,100001,2):
        if SP[q]!=q or q%3!=2:continue
        d=order(2,q)
        if d>1 and d%2:
            R.setdefault(d,q)
    minimal={}
    for d,q in sorted(R.items()):
        if any(d%e==0 for e in minimal):continue
        assert pow(2,d,q)==1 and all(pow(2,d//l,q)!=1 for l in fs(d))
        minimal[d]=q
    table=[]
    for r in range(1,8):
        allowed=[t for t in range(2,10) if (1<<(t-1))+r<=9]
        table.append([r,max(allowed),9-r])
    return {'bad_orders':len(R),'minimal_bad_orders':len(minimal),'examples':list(map(list,minimal.items()))[:20], 'width8_Fermat_bounds':table,
            'excluded_odd_k_up_to_10000':sum(any(k%d==0 for d in minimal) for k in range(3,10001,2))}

if __name__=='__main__':
    out={'normalization':dict(normalization()),'local_forests':[forest(S,B) for S,B in [({5},2**20),({3,5,7},2**18),({7,11},2**18),({3,11,19},2**18)]], 'Fermat_sieve':odd_k_restrictions()}
    print(json.dumps(out,sort_keys=True));print('PASS')
