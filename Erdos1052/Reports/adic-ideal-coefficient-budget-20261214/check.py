from collections import Counter
from math import prod, log2
from random import Random


def multiply(a,b):
    out={}
    for x,c in a.items():
        for y,d in b.items():
            assert not (x&y)
            out[x|y]=out.get(x|y,0)+c*d
    return {k:v for k,v in out.items() if v}


def val(p,n):
    n=abs(n); assert n
    j=0
    while n%p==0:
        n//=p; j+=1
    return j


def test_forest(parent,h,w,actual_e=None):
    n=len(parent); roots=[]; children=[[] for _ in parent]
    for v,p in enumerate(parent):
        if p<0: roots.append(v)
        else: assert p<v; children[p].append(v)
    positive={v for v in range(n) if w[v]}
    Hplus=sum(h[v] for v in positive); Y=sum(h)
    closure=[set() for _ in parent]
    for v in range(n):
        closure[v]={v} | (closure[parent[v]] if parent[v]>=0 else set())
    S=set().union(*(closure[v] for v in positive)) if positive else set()
    t=sum(not any(c in S for c in children[v]) for v in S)
    pol=[None]*n; labels=[0]*n; constants=[0]*n
    for v in reversed(range(n)):
        p={0:1}
        for c in children[v]: p=multiply(p,pol[c])
        shift=(1<<v) if v in positive else 0
        p={k|shift:(1<<h[v])*c for k,c in p.items()}
        p[0]=p.get(0,0)-1
        pol[v]={k:c for k,c in p.items() if c}
        labels[v]=(1<<h[v])*5**w[v]*prod(labels[c] for c in children[v])-1
        constants[v]=p[0]
        assert constants[v]%2 and labels[v]%2
    p={0:1}
    for v in roots: p=multiply(p,pol[v])
    coeff={k:2*c for k,c in p.items()}; coeff[0]-=1
    expected=set()
    for j in range(1<<len(positive)):
        selected={v for i,v in enumerate(sorted(positive)) if j>>i&1}
        if all((closure[v]&positive)<=selected for v in selected):
            expected.add(sum(1<<v for v in selected))
    assert set(coeff)==expected
    assert coeff[0]%2 and coeff[0]
    terms=[]; checks=0
    for mask,c in coeff.items():
        if mask==0:continue
        J={v for v in positive if mask>>v&1}
        F=set().union(*(closure[v] for v in J))
        boundary=[v for v in range(n) if v not in F and (parent[v]<0 or parent[v] in F)]
        HF=sum(h[v] for v in F)
        Hzero=sum(h[v] for v in F-J)
        assert c==(1<<(HF+1))*prod(constants[v] for v in boundary)
        assert val(2,c)==1+HF
        U=abs(c)//(1<<(HF+1))//5**val(5,c)
        assert U>=1 and U<=1<<(Y-Hplus-Hzero+t)
        terms.append((sum(w[v] for v in J),c))
        checks+=1
    actual=2*prod(labels[v] for v in roots)-1
    assert coeff[0]+sum(c*5**d for d,c in terms)==actual
    carries=0
    if actual_e is not None:
        assert actual==5**actual_e
        s=coeff[0]
        terms.sort()
        for d,c in terms:
            assert s%5**d==0
            assert (s//5**d)%2
            s+=c*5**d
            carries+=1
        assert s==5**actual_e
    return checks,carries


def main():
    rng=Random(20261214)
    count=Counter()
    for n in range(1,13):
        for _ in range(100):
            parent=[rng.randrange(-1,i) for i in range(n)]
            h=[rng.randrange(1,5) for _ in parent]
            w=[rng.randrange(0,4) if rng.randrange(3) else 0 for _ in parent]
            k,c=test_forest(parent,h,w)
            count['abstract_forests']+=1;count['nonempty_ideal_coefficients']+=k
    k,c=test_forest([-1,0,1],[1,1,4],[0,0,1],4)
    count['actual_five_source_forests']+=1;count['actual_ideal_coefficients']+=k;count['actual_carries']+=c
    for parent,h,w,e in [([-1],[2],[0],1),([-1,0],[1,3],[0,0],2)]:
        k,c=test_forest(parent,h,w,e);count['exact_source_controls']+=1;count['control_carries']+=c
    print(dict(sorted(count.items())))
    print('PASS: exact coefficient identities and arithmetic bounds; not a test of the Subspace Theorem')
    L=log2(5)
    for t in range(1,5): print(t,round(L**t/t**t,8),round(L**t/(t+1)**(t+1),8))


if __name__=='__main__':main()
