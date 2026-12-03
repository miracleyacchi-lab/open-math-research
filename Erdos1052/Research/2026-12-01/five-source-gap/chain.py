#!/usr/bin/env python3
"""Maximum deterministic ideal five-cost over ALL compositions of dyadic budget H."""
import json
from audit import v5, logfloor

LIMIT=18
BASE={1:(2,0),2:(4,0),4:(6,1)}

def maxima(C,limit):
    best=[0]*(limit+1)
    count=[0]*(limit+1)
    def walk(H,R,W):
        count[H]+=1
        best[H]=max(best[H],W)
        if H==limit:return
        n=R+C*2**H
        t=v5(n)
        for h in range(1,limit-H+1):
            walk(H+h,n//5**t,W+t)
    walk(0,1,0)
    assert count==[1]+[2**(h-1) for h in range(1,limit+1)]
    return best,count

def main():
    out=[]
    for b,(H0,W0) in BASE.items():
        C=5**b+1
        best,count=maxima(C,LIMIT)
        crude=[sum(logfloor(2*C*2**j,5) for j in range(1,h)) for h in range(LIMIT+1)]
        assert all(v<=c for v,c in zip(best,crude))
        rows=[]
        for X in range(1,31):
            H5=(5**X).bit_length()-1
            H=H5-H0
            if 1<=H<=LIMIT:
                rows.append({'X':X,'H5':H5,'H_packet':H,'max_W':best[H],'e_upper':X+W0+best[H],'coarse_upper':X+W0+crude[H]})
        out.append({'b':b,'H0':H0,'W0':W0,'max_W':best,'composition_counts':count,'rows':rows})
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
