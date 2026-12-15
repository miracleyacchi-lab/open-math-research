"""Prime-guard rational-tail graph, exact for any finite D,Q (small toy tests).
This is not a primality test for unbounded paths.
"""
from math import gcd

def smooth_group(n):
    assert gcd(n,10)==1
    seen={1%n};todo=list(seen)
    for a in todo:
        for m in (2,5):
            b=a*m%n
            if b not in seen:
                seen.add(b);todo.append(b)
    return seen

def graph(D,Q=1,smooth=False):
    assert D>1 and gcd(D*Q,10)==1
    zp=[z for z in range(Q) if gcd(z*(z+1),Q)==1]
    U=smooth_group(D*Q) if smooth else None
    states={(r,z) for r in range(1,D,2) if gcd(r,D)==1
            for z in zp if U is None or (D*z-r)%(D*Q) in U}
    g={s:[] for s in states}
    for h in range(1,(2*D).bit_length()):
        w=0
        while (m:=(1<<h)*5**w)<2*D:
            if (h+w)%2:
                for r in range((D//m+1)|1,(2*D-1)//m+1,2):
                    if gcd(r,D)!=1:continue
                    t=m*r-D
                    for z in zp:
                        v=(t,(m*z-1)%Q)
                        if (r,z) in states and v in states:
                            g[r,z].append((v,m))
            w+=1
    return g

def scc(g):
    """Iterative Kosaraju, no nonstandard packages."""
    rev={x:[] for x in g}
    for x in g:
        for y,m in g[x]:rev[y].append(x)
    seen=set();order=[]
    for x in g:
        if x in seen:continue
        seen.add(x);stack=[(x,0)]
        while stack:
            y,k=stack[-1]
            if k==len(g[y]):order.append(y);stack.pop();continue
            stack[-1]=(y,k+1);z=g[y][k][0]
            if z not in seen:seen.add(z);stack.append((z,0))
    seen=set();out=[]
    for x in reversed(order):
        if x in seen:continue
        C={x};seen.add(x);todo=[x]
        for y in todo:
            for z in rev[y]:
                if z not in seen:seen.add(z);C.add(z);todo.append(z)
        out.append(C)
    return out

def cycle_counts(g):
    cyclic=branching=0
    for C in scc(g):
        ds=[sum(y in C for y,m in g[x]) for x in C]
        if any(ds):
            cyclic+=1
            if max(ds)>1:branching+=1
    return cyclic,branching

if __name__=='__main__':
    # Synthetic denominator controls demonstrate that guards add information.
    # These are NOT denominators of an actual H2 solution, and no cyclic
    # state model is asserted to be a prime ray.
    for D,Q in [(41,7),(133,7),(371,7),(533,13),(237,79)]:
        base=cycle_counts(graph(D))
        guarded=cycle_counts(graph(D,Q))
        smooth=cycle_counts(graph(D,Q,True))
        assert base[1]>0
        assert guarded[1]==0 and smooth[1]==0
        print('toy',D,Q,'base/guard/smooth (cyclic,branching)',base,guarded,smooth)
    assert cycle_counts(graph(939))==(0,0)
    print('all guarded graph controls passed')
