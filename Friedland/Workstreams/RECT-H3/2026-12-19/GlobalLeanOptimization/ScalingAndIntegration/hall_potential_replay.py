#!/usr/bin/env python3
"""Replace only the cyclic interval loop; compare against the original hash."""
from pathlib import Path
from hashlib import sha256
import sys, time, runpy, resource, contextlib, io

src=Path(sys.argv[1])
legacy=runpy.run_path(str(src))
scope=legacy["verify"].__globals__
stats={"candidate_windows":0, "potential_checks":0, "interval_upper_bound_checks":0}
def via_potential(a,b,t):
    M,K,d,e,X=legacy["graph"](a,b,t)
    S=[m*j for m,j in zip(M,d)]
    extra=sum(S)-sum(max(x,0) for x in X)
    if extra<0 or min(d)<=0:return
    assert min(M)>0 and min(K)>0 and min(e)>0
    assert sum(M)==legacy["ceil"](a*b*(a+b-2+t),2*(a+b-2)+t)
    if min(M)<max(K):return
    Z=[max(x,0)+(i+1)*extra//a-i*extra//a for i,x in enumerate(X)]
    assert sum(S)==sum(Z) and all(z>=max(0,x) for z,x in zip(Z,X))
    for h in (2,3):
        if any(m<(h-1)*(j+2) for m,j in zip(M,d)):continue
        if any(legacy["ceil"](m,(m-h+1)//(j+1))>min(e) for m,j in zip(M,d)):continue
        credit=[sum(S[(i-j)%a] for j in range(1,h)) for i in range(a)]
        for k in range(2,a-h+1):
            for g in range(a):
                J=[(g-k-i)%a for i in range(h)]
                if sum(M[j] for j in J)+Z[g]+(e[g]-1)*max(d[j] for j in J)>K[g]*e[g]:
                    break
            else:
                P=[0]
                for i in range(a):P.append(P[-1]+Z[(i+k)%a]-S[i])
                assert P[-1]==0
                stats["candidate_windows"]+=1
                stats["potential_checks"]+=a
                stats["interval_upper_bound_checks"]+=a*(a-h)
                if max(P)<=min(p+c for p,c in zip(P,credit)):
                    return h,k
    return None

scope["hall_window"]=via_potential
buf=io.StringIO()
start=time.perf_counter()
with contextlib.redirect_stdout(buf):legacy["verify"]()
print(buf.getvalue(),end="")
assert buf.getvalue()==src.with_suffix(".log").read_text()
print("exact original log matched; SHA256(source)",sha256(src.read_bytes()).hexdigest())
print("stats",stats,"wall_s",round(time.perf_counter()-start,3),"maxRSS_KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
