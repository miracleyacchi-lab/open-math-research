"""Exact constructive multi-pivot half-arm rank witnesses. No random inputs."""
from collections import Counter
from itertools import product

# In the initial partial conormal, a cell has either two free coordinates
# (color None) or one on the annihilator of own slope color+1.
def witness(a,b,t,colors):
    h=len(colors); assert t>=3 and h<=min(t-2,a-t,b-t)
    live={}
    for i,j in product(range(a),range(b)):
        if i<t and j<t: continue
        if i>=t and t<=j<t+h and i==j: continue
        if t<=j<t+h:
            c=colors[j-t]
            if i<t and i!=c: continue
            live[i,j]=c
        else: live[i,j]=i if i<t else j if j<t else None
    initial=live.copy(); probes=[]; capacities=[]
    def kill(*cells):
        assert 1<=len(cells)<=2
        rows=sorted({i for i,j in cells}); cols=sorted({j for i,j in cells})
        support={(i,j) for i in rows for j in cols if (i,j) in live}
        assert support==set(cells),(a,b,t,colors,cells,support)
        if len(cells)==2:
            c1,c2=(live[x] for x in cells); assert c1 is not None and c2 is not None and c1!=c2
        cap=sum(2 if live[x] is None else 1 for x in cells)
        assert cap<=2
        probes.append((rows,cols));capacities.append(cap)
        for x in cells: del live[x]
    def pair_all(cells):
        cells=list(cells); assert len(cells)%2==0
        while cells:
            counts=Counter(live[x] for x in cells)
            assert max(counts.values())<=len(cells)//2,(a,b,t,colors,cells,counts)
            c1,c2=sorted(counts,key=lambda c:(-counts[c],c))[:2]
            x=next(x for x in cells if live[x]==c1);y=next(x for x in cells if live[x]==c2)
            kill(x,y);cells.remove(x);cells.remove(y)
    # All ordinary unmarked-unmarked cells.
    for x in list(live):
        if live[x] is None: kill(x)
    strip1=[]
    for j in range(t+h,b):
        cells=[(i,j) for i in range(t)]
        if t%2:
            x=(len(strip1)%2,j); strip1.append(x); cells.remove(x)
        pair_all(cells)
    # Pair the extra marked cell of every special column with a marked-column
    # cell in its special diagonal row; then pair within each unmarked row.
    strip2=[]; odd=(t+h)%2
    start=1-live[strip1[-1]] if len(strip1)%2 else 0
    for i in range(t,a):
        cells=[(i,j) for j in range(b) if (i,j) in live]
        if odd:
            j=(start+len(strip2))%2; x=(i,j);strip2.append(x);cells.remove(x)
        if i<t+h:
            c=colors[i-t]; z=next(x for x in cells if x[1]<t and x[1]!=c)
            kill((c,i),z);cells.remove(z)
        pair_all(cells)
    for strip in (strip1,strip2):
        for k in range(0,len(strip)-1,2):kill(strip[k],strip[k+1])
    remaining=list(live)
    if remaining:kill(*remaining)
    assert not live
    N=2*a*b-t*(a+b)-h*a
    assert sum(capacities)==N and capacities==[2]*(N//2)+([1] if N%2 else [])
    return initial,probes,capacities

def check_rank(initial,probes,capacities,p):
    # Independently form actual vector-valued radial evaluations on the
    # coordinate conormal. Incremental modular elimination verifies ALL prefixes.
    basis=[]
    for cell,c in initial.items():
        if c is None:basis.extend([(cell,1,0),(cell,0,1)])
        else:basis.append((cell,-(c+1),1))
    piv={};expected=0
    for (rows,cols),cap in zip(probes,capacities):
        for component in (1,2):
            v=[x[component]%p if x[0][0] in rows and x[0][1] in cols else 0 for x in basis]
            while any(v):
                j=next(j for j,x in enumerate(v) if x)
                if j not in piv:
                    inv=pow(v[j],-1,p);piv[j]=[(x*inv)%p for x in v];break
                c=v[j];v=[(x-c*y)%p for x,y in zip(v,piv[j])]
        expected+=cap;assert len(piv)==expected
    assert len(piv)==len(basis)

if __name__=='__main__':
    count=rank_count=0
    for t in range(3,11):
        for h in range(t-1):
            for da,db in product(range(4),repeat=2):
                a=t+max(1,h)+da;b=t+max(1,h)+db
                for colors in (tuple(0 for _ in range(h)),tuple(i%t for i in range(h)),tuple((i//2)%t for i in range(h))):
                    initial,probes,cap=witness(a,b,t,colors);count+=1
                    if da==db==0 and t<=8:
                        for p in (1009,1013):check_rank(initial,probes,cap,p);rank_count+=1
    print('constructive coordinate pairings:',count)
    print('independent modular elimination of every prefix:',rank_count)
