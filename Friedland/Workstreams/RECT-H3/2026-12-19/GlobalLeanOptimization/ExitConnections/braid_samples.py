from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys
p=Path(sys.argv[1])/'Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/braid_window.py'
s=spec_from_file_location('window',p)
mod=module_from_spec(s);s.loader.exec_module(mod)
for a,b,c in [(25,100,185),(25,102,180),(25,248,357)]:
    L=a+b-2;t=c-L
    method,park,cap,num,last,_,_=mod.gate(a,b,t,t)
    r=mod.ceil(a*b*c,L+c);sig=r*(L+c)-a*b*c
    M=[(i+1)*r//a-i*r//a for i in range(a)]
    K=[b-f for f in M];d=[M[i]-K[(i+1)%a] for i in range(a)]
    W=num*cap+last
    ell=[c-M[g]-M[(g-1)%a] for g in range(a)]
    N=[r-M[g]-M[(g-1)%a] for g in range(a)]
    sg=[(i+1)*sig//a-i*sig//a for i in range(a)]
    Z=[K[g]*ell[g]-N[g]+sg[g] for g in range(a)]
    dx=[M[i]*d[i]-Z[(i+2)%a] for i in range(a)]
    assert sum(dx)==0
    C=[0]
    for i in range(1,a): C.append(C[-1]+dx[i])
    y=[v-min(C)+W*max(d) for v in C]
    qr=[divmod(y[i],d[i]) for i in range(a)]
    q=[p[0] for p in qr];z=[p[1] for p in qr]
    u=[(d[i]-z[i])%2 for i in range(a)]
    core=[M[i]-q[i]-1-u[i] for i in range(a)]
    types=[];features=[]
    for g in range(a):
        i=(g-2)%a;j=(g-3)%a
        v=0 if park else mod.ceil(q[i]+1-W+core[j],K[g])
        h=ell[g]-q[j]-2-v
        assert K[g]*h+sg[g]>=core[i]*(d[i]+1) and h>0
        width=K[g] if method!='embedded' else min(K[g],core[i]-3)
        n=min(d[i]+1,width)
        pp=min(core[i],mod.ceil(width*h,n))
        t='separate' if core[i]<=h else 'side_full' if n>=width else 'q1' if h<pp<2*h else 'q2+'
        types.append(t);features.append((g,M[i],d[i],width,h,core[i],pp,sg[g]))
    assert len(set(types))==1
    print(f'{a},{b},{c};{r} {method} park={park} all {a} receivers {types[0]} g0={features[0]}')
