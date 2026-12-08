"""Independent small dynamic programs versus the all-parameter capacity formula."""
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


def ceildiv(a,b):
    return -((-a)//b)


def F(n,S,l,u):
    if n==0:
        assert S==0
        return 0
    assert n*l<=S<=n*u
    o=max(S%2,n*(l+l%2)-S,S-n*(u-u%2),0)
    assert 0<=o<=n and (S-o)%2==0
    return (S-o)//2


def capacity(m,D,H,T):
    h=m-1
    tau=max(4,ceildiv(H+2,h))
    if tau>m or not D*tau<=T<=D*m:
        return None
    p0=min(tau//2,h*tau-H)
    delta=tau//2-p0
    assert p0>=2 and delta>=0
    if delta==0:
        return F(D,T,tau,m)
    j=min(D,T-D*tau)
    if j==0:
        return D*p0
    Q=T-(D-j)*tau
    return (D-j)*p0+F(j,Q,tau+1,m)


def step(dp, options):
    out={}
    for total, value in dp.items():
        for t,p in options:
            new=total+t
            out[new]=max(out.get(new,-10**9),value+p)
    return out


def main():
    floor_cases=0
    for l in range(2,11):
        for u in range(l,l+6):
            dp={0:0}
            for n in range(1,7):
                dp=step(dp,[(t,t//2) for t in range(l,u+1)])
                for S in range(n*l,n*u+1):
                    assert F(n,S,l,u)==dp[S]
                    floor_cases+=1
    donor_cases=0
    for m in range(6,26):
        for H in range(0,m*m+1):
            options=[]
            for t in range(4,m+1):
                p=min(t//2,(m-1)*t-H)
                if p>=2:
                    options.append((t,p))
            dp={0:0}
            for D in range(1,6):
                dp=step(dp,options)
                for T in range(0,D*m+1):
                    assert capacity(m,D,H,T)==dp.get(T), (m,D,H,T,capacity(m,D,H,T),dp.get(T))
                    donor_cases+=1
    example=capacity(36,3,36*36-361,81)
    assert example==30
    out={"status":"PASS","parity_allocation_DP_comparisons":floor_cases,
         "original_donor_capacity_DP_comparisons":donor_cases,
         "domains":{"m":[6,25],"H":"all integers0..m²","D":[1,5],"T":"all integers0..D*m"},
         "critical_example_maximum_supply":example,
         "scope":"finite transcription controls; general proof in DONOR_CAPACITY.md"}
    (HERE/"CAPACITY_CHECKS.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out))


if __name__=="__main__":
    main()
