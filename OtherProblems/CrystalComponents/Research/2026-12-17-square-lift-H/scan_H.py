"""Complete bounded-H exclusion for i>=3; all arithmetic exact."""
from math import gcd,isqrt
import argparse

def val(p,i):
    a,b=0,1
    for _ in range(1,i): a,b=b,(p-2)*b-a+1
    return 2*p*b*(2*b-1)

def scan(B):
    pcap=max(31,64*B*B-1,isqrt((7*B*B)**7-1))
    stats=dict(pcap=pcap,first_rows=0,nonempty_intervals=0,q_candidates=0,divisible=0,balanced=0,H_candidates=0,hits=0)
    for p in range(5,pcap+1):
        tprev,t=1,p-1
        i=2
        while True:
            tprev,t=t,(p-2)*t-tprev+1
            i+=1
            k=2*t-1
            if k+1>=8*B*B*p*(p-1): break
            if i>=4 and p>=64*B*B: break
            stats['first_rows']+=1
            N=p*k*(k+1)
            qmin=max(4,(k+1)//(8*B*B*p)+1)
            if qmin>=p or val(qmin,i+1)>N: continue
            lo,hi=qmin,p
            while hi-lo>1:
                mid=(lo+hi)//2
                if val(mid,i+1)<=N:lo=mid
                else:hi=mid
            stats['nonempty_intervals']+=1
            for q in range(qmin,lo+1):
                stats['q_candidates']+=1
                if N%q: continue
                d=gcd(p,q)
                if (k+1)*d*d>=8*B*B*p*q: continue
                stats['divisible']+=1
                z=isqrt(1+4*(N//q))
                if z*z!=1+4*(N//q):continue
                l=(z-1)//2
                if l<=k or l%2==0:continue
                stats['balanced']+=1
                H=gcd(k+1,l+1)//2
                if not 1<=H<=B: continue
                stats['H_candidates']+=1
                u,v=0,1;j=1
                while 2*v-1<l:
                    u,v=v,(q-2)*v-u+1;j+=1
                if 2*v-1==l:
                    assert j>i
                    print('COLLISION',p,q,i,j,H,N-1,flush=True)
                    stats['hits']+=1
    print(dict(max_H=B,**stats),flush=True)
    return stats
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-H',type=int,default=2);a=ap.parse_args();scan(a.max_H)
