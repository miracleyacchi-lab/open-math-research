"""Complete relaxed root-product search after the proved even-e cap.
No primality assumption on surviving p; every actual solution is covered.
For K values with cap/b<121, gcd(v,105)=1 forces v prime.
"""
from core import *
import sys,json,time
K=int(sys.argv[1]) if len(sys.argv)>1 else 10**6
all_rows=[]
for b in (2,4):
    E=quadratic_cap(K,b)
    # No-leaf refinement: if 16 is too large, wheel admits only w=4,6.
    # Both labels fail source condition for all e up to E (explicit check).
    N=isqrt((7*E-1)//16)
    al=[w for w in range(1,N+1) if w%2==0 and not any(w%o==z for p,o,z in FILTERS)]
    es=[e for e in range(41,E+1) if e%(2*b)==b and gcd(e//b,105)==1]
    noleaf=all(pow(5,e,2*5**w-1)!=(2*5**w-2) for e in es for w in al)
    if noleaf:E=min(E,no_leaf_cap(K,b));es=[e for e in es if e<=E]
    assert all(prime(e//b) for e in es), 'this run supports prime odd part only'
    for e in es:
        Q=(5**e+1)//(5**b+1);assert Q*(5**b+1)==5**e+1
        count={'nodes':0,'w_cases':0,'J_cases':0,'divisor_hits':0};hits=[];max_depth=0
        # A conservative exact mixed exponent bound, independent of floating logs.
        # 5^(w^2) < (2J)^e <= (2K)^e. This cap is NOT imposed arbitrarily.
        t=(2*K)**e; wcap=0
        while 5**((wcap+1)**2)<t:wcap+=1
        def rec(R,B,last,roots):
            global max_depth
            count['nodes']+=1;max_depth=max(max_depth,len(roots))
            if R==1:
                hits.append(roots);return
            assert R>1 and R%5
            m=min(wcap,max(vp(R-1,5),vp(R+1,5)))
            for w in range(last[0],m+1):
                count['w_cases']+=1
                a=5**w;start=pow(a,-1,e)
                for J in range(start,B+1,e):
                    count['J_cases']+=1
                    if J%2==0 or J%5==0:continue
                    p=2*a*J-1
                    if p<=1 or p<2*e+1 or (w,p)<=last:continue
                    if noleaf and J==1:continue
                    # Necessary exact root order tests; primality deliberately not assumed.
                    if R%p or pow(5,e,p)!=p-1:continue
                    count['divisor_hits']+=1
                    rec(R//p,B//J,(w,p),roots+[[w,J,p]])
        rec(Q,K,(0,0),[])
        assert not hits,(e,K,hits)
        row=dict(b=b,e=e,K=K,cap=E,leaf_candidates=al,no_leaf_refinement=noleaf,wcap=wcap,counts=count,max_depth=max_depth,hits=hits)
        all_rows.append(row);print(json.dumps(row),flush=True)
print(json.dumps(dict(K=K,rows=len(all_rows),totals={k:sum(r['counts'][k] for r in all_rows) for k in ('nodes','w_cases','J_cases','divisor_hits')},all_closed=True)),flush=True)
