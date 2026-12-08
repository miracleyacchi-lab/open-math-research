"""Exact small-partition audit of the arbitrary-size forest capacity theorem."""
from pathlib import Path
import hashlib
import json

HERE=Path(__file__).resolve().parent


def ceildiv(a,b):
    return -((-a)//b)


def parts(n,lower=1):
    if n==0:
        yield ()
    else:
        for x in range(lower,n+1):
            for suffix in parts(n-x,x):
                yield (x,)+suffix


def data(ks):
    t=sum(ks)
    costs=[k*(k-1)//2 for k in ks]
    C=sum(costs)
    P=sum(k-1 for k in ks)
    M=sum(k//2 for k in ks)
    good=2*max(ks)<=t and 2*max(costs)<=C
    return C,P,M,good


def balanced(t,s):
    q,u=divmod(t,s)
    return (q,)*(s-u)+(q+1,)*u


def minimum(t,P):
    if not 0<=P<=t-1 or t<2:
        return None
    s=t-P
    if P==1 or s==1:
        return None
    if s==2 and t%2:
        return None
    if (t,s)==(7,3):
        return 6
    return data(balanced(t,s))[0]


def optimum(t,c):
    if t<2 or c<0:
        return None
    c0=min(c,t*(t-1)//2)
    z=1+2*c0//t
    s0=ceildiv(z*t-c0,z*(z+1)//2)
    s=max(s0,2+t%2)
    if s==t-1:
        s=t
    if t==7 and s==3 and c<6:
        s=4
    ks=(1,3,3) if (t,s)==(7,3) else balanced(t,s)
    C,P,M,good=data(ks)
    assert sum(ks)==t and C<=c and good and P==t-s
    return {"P":P,"M":M,"C":C,"clusters":ks,"s0":s0,"s":s,"z":z}


def main():
    partitions=0
    minimum_cases=0
    maximum_cases=0
    unrestricted_cases=0
    exceptions=[]
    for t in range(1,31):
        valid=[]
        min_by_P={}
        unrestricted_by_s={}
        for ks in parts(t):
            partitions+=1
            C,P,M,good=data(ks)
            s=len(ks)
            unrestricted_by_s[s]=min(unrestricted_by_s.get(s,10**9),C)
            if good:
                valid.append((C,P,M,ks))
                min_by_P[P]=min(min_by_P.get(P,10**9),C)
        for P in range(t):
            assert minimum(t,P)==min_by_P.get(P),(t,P,minimum(t,P),min_by_P.get(P))
            minimum_cases+=1
        for c in range(0,t*(t-1)//2+3):
            if t>=2:
                c0=min(c,t*(t-1)//2)
                z=1+2*c0//t
                s0=ceildiv(z*t-c0,z*(z+1)//2)
                brute_s=min(s for s,cost in unrestricted_by_s.items() if cost<=c)
                assert s0==brute_s,(t,c,s0,brute_s)
                unrestricted_cases+=1
            pred=optimum(t,c)
            brute=max((P for C,P,M,ks in valid if C<=c),default=None)
            assert (None if pred is None else pred["P"])==brute,(t,c,pred,brute)
            if pred is not None:
                assert 2*pred["M"]>=pred["P"]
            maximum_cases+=1
            if (t,c) in [(2,0),(3,100),(4,1),(4,2),(7,5),(7,6),(8,7),(8,12)]:
                exceptions.append({"t":t,"budget":c,"optimum":pred})
    # Explicit t3 large-budget endpoint beyond the bounded budget loop.
    assert optimum(3,100)["P"]==0
    examples=[{"t":t,"budget":c,**optimum(t,c)} for t,c in [(42,34),(97,150),(96,100)]]
    out={"status":"PASS","all_integer_partitions_checked":partitions,
         "domain_t":[1,30],"prescribed_supply_minimum_checks":minimum_cases,
         "budget_maximum_checks":maximum_cases,"unrestricted_inverse_checks":unrestricted_cases,
         "endpoint_controls":exceptions,"formula_examples_no_rank_novelty_claim":examples,
         "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         "scope":"finite exact transcription controls; all-size proof in FOREST_CLUSTER_CAPACITY.md"}
    (HERE/"CAPACITY_CHECKS.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out))


if __name__=="__main__":
    main()
