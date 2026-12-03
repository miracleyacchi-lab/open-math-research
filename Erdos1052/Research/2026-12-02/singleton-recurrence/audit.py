"""Exact regression for the singleton-cut proof. Not a verification of Evertse's theorem."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from random import Random
import json


def prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    return all(n % d for d in range(3,isqrt(n)+1,2))


def ordinary(n):
    h=t=0
    while n%2==0: n//=2;h+=1
    while n%5==0: n//=5;t+=1
    a=[];d=3
    while d*d<=n:
        while n%d==0: a.append(d);n//=d
        d+=2
    if n>1:a.append(n)
    return 2**h*5**t,a


def ratio(labels): return prod((Q(x+1,x) for x in labels),start=Q(1))

def tail_bound(m): return Q(10*(m+1)**2+16*(m+1)+24,2**m)


def check_tree(nodes):
    roots=set();N=1
    for p in sorted(nodes):
        m,cs=nodes[p]
        assert p+1==m*prod(cs) and len(set(cs))==len(cs)
        assert set(cs)<=roots and m>=2 and m%2==0
        sm=m
        for q in (2,5):
            while sm%q==0:sm//=q
        assert sm==1
        roots.difference_update(cs); roots.add(p);N*=m
    assert ratio(nodes)==Q(N,prod(roots))
    return N,roots


def check_cut(nodes,p):
    small={x:v for x,v in nodes.items() if x<=p}
    N,roots=check_tree(small)
    assert roots=={p}
    window=sorted(x for x in nodes if p<x<=p*p)
    K=len(window)
    assert any(x>p*p for x in nodes)
    T=ratio(nodes);A,B=T.numerator,T.denominator;V=B*N;r=A*p-V
    assert r>0
    paths={p:(p,1,Q(0))}
    for x in window:
        m,cs=nodes[x]
        assert len(cs)<=1 # two available children >=p -> x>p*p
        if not cs: paths[x]=(x,m,Q(1,m))
        else:
            base,C,s=paths.pop(cs[0])
            C*=m;s+=Q(1,C)
            paths[x]=(base,C,s)
    # Recover each positive term from the actual paths, independently of F_H.
    parent={cs[0]:x for x,(m,cs) in nodes.items() if x in window and cs}
    terms=[];s0=Q(0);us=[];den=[]
    for base in [p]+[x for x in window if not nodes[x][1]]:
        x=base;C=1;ss=Q(0)
        if base!=p:
            C=nodes[base][0];ss=Q(1,C);terms.append(Q(V,C));den.append(C)
        while x in parent:
            x=parent[x];C*=nodes[x][0];ss+=Q(1,C)
            terms.append(Q(A if base==p else V,C));den.append(C)
        if base==p:s0=ss
        else:us.append(ss)
    assert len(terms)==K
    assert s0<1 and all(0<u< Q(2,p) for u in us)
    assert all(d<=2*p*p for d in den)
    D=lcm(*den) if den else 1
    assert D<=4*p**4
    Fh=ratio(x for x in nodes if x<=p*p)
    J=prod((1-u for u in us),start=Q(1))
    assert Fh==Q(N,1)/(p-s0)/J
    L=Q(r)-sum(terms,Q(0))
    Z=A*(p-s0)*J-V
    assert L>0 and Z>0
    assert L==Z/J+V*(1/J-1-sum(us,Q(0)))
    assert all((t*D).denominator==1 for t in terms)
    m=(p*p).bit_length()-1
    U=tail_bound(m)
    exact_tail=sum((Q(1,x) for x in nodes if x>p*p),Q(0))
    assert Z<=A*p*exact_tail
    # The uniform tail estimate is checked only on actual prime forests separately.
    if p>=4*max(1,K):
        assert J>=Q(1,2)
        assert L<=2*Z+Q(8*A*K*K,p)
    return {'p':p,'K':K,'leaves':len(us),'gap_positive':True,'max_den_ok':True,
            'tail_size':len([x for x in nodes if x>p*p])}


def generate():
    rng=Random(20261202)
    smooth=sorted({2**h*5**t for h in range(1,15) for t in range(6)})
    # Valid complete prime forests, rooted at a smooth-minus-one prime.
    actual=[]
    for p in [7,19,31,79,127,199,499,1279,13,37,103,313,487,1063]:
        initial={}
        def descend(x):
            assert prime(x) and x not in initial
            m,cs=ordinary(x+1);initial[x]=(m,cs)
            for c in cs:descend(c)
        descend(p)
        assert check_tree(initial)[1]=={p}
        for i in range(30):
            nodes=dict(initial);roots={p};last=p
            for _ in range(i%7):
                # Below p^2 only empty or singleton child sets are possible.
                opts=[]
                for c in [()]+[(r,) for r in sorted(roots)]:
                    d=prod(c)
                    for z in smooth:
                        x=z*d-1
                        if x>p*p:break
                        if x>last and x not in (2,5) and prime(x):opts.append((x,z,list(c)))
                if not opts:break
                x,z,c=rng.choice(opts);nodes[x]=(z,c);roots.difference_update(c);roots.add(x);last=x
            # Fixed large Mersenne prime gives a genuine additional component.
            big=2**31-1
            assert big>p*p and prime(big)
            nodes[big]=(2**31,[])
            actual.append((p,nodes))
    # Relaxed integer-label trees, including explicit branching above p^2.
    relaxed=[]
    for i in range(1000):
        p=2**rng.randint(5,12)*5**rng.randint(0,3)-1
        nodes={p:(p+1,[])};roots={p};last=p
        for _ in range(rng.randrange(9)):
            opts=[]
            for c in [()]+[(r,) for r in sorted(roots)]:
                d=prod(c)
                for z in smooth:
                    x=z*d-1
                    if x>p*p:break
                    if x>last:opts.append((x,z,list(c)))
            if not opts:break
            x,z,c=rng.choice(opts);nodes[x]=(z,c);roots.difference_update(c);roots.add(x);last=x
        # Consume all frontier roots with a smooth multiplier chosen to jump above p^2.
        d=prod(roots);z=2
        while z*d-1<=p*p:z*=2
        x=z*d-1;nodes[x]=(z,sorted(roots))
        relaxed.append((p,nodes))
    return actual,relaxed


def main():
    act,rel=generate();tail_checks=0;branch_cases=0;large_cut=0;nonzero_window=0;all_data=[]
    for typ,rows in [('prime',act),('integer',rel)]:
        for p,nodes in rows:
            check_tree(nodes)
            if typ=='prime':
                for x,(z,cs) in nodes.items():assert prime(x) and ordinary(x+1)==(z,cs)
                for m in range(1,33):
                    assert sum((Q(1,x) for x in nodes if x>2**m),Q(0))<=tail_bound(m)
                    tail_checks+=1
            z=check_cut(nodes,p)
            if p>=4*max(1,z['K']):large_cut+=1
            if z['leaves']>0:branch_cases+=1
            if z['K']>0:nonzero_window+=1
            all_data.append((typ,z))
    # Independent-readable integer models, not evidence about infinite paths.
    from pathlib import Path
    data=[{'kind':typ,'p':p,'vertices':[[x,m,c] for x,(m,c) in sorted(nodes.items())]}
          for typ,rows in [('prime',act),('integer',rel)] for p,nodes in rows]
    Path('controls.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(json.dumps({'status':'SINGLETON_CUT_EXACT_REGRESSIONS_OK','actual_prime_forests':len(act),
      'relaxed_integer_forests':len(rel),'window_identities':len(all_data),'positive_window_cases':nonzero_window,
      'new_leaf_windows':branch_cases,'large_cut_error_controls':large_cut,'uniform_tail_controls':tail_checks,
      'evertse_theorem':'external paper input; no numerical verification claimed'},indent=2))

if __name__=='__main__':main()
