#!/usr/bin/env python3
"""Original CENTERED paired branch: exact integer census, not a Lean proof."""
from collections import Counter
from hashlib import sha256
from math import isqrt
import json, resource, runpy, sys, time

EXPECTED = "854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5"
blob=open(sys.argv[1],"rb").read()
assert sha256(blob).hexdigest() == EXPECTED
G=runpy.run_path(sys.argv[1])
pinned_check=G["check"]
pinned_graph=G["graph"]
rank=lambda a,b,c: (a*b*c+(a+b-2+c)-1)//(a+b-2+c)
all_pairs=[]
old=sha256()
counts=Counter()
class Digest:
    def update(self,data):
        # old source already verified capacity/delivery for each data row
        fmt=data.decode('ascii').rstrip().split(',')
        a,b,t=map(int,fmt[:3])
        packets=tuple(tuple(map(int,x.split(':'))) for x in fmt[3:])
        assert len(packets)==a
        old.update(data)
        self.original.update(data)
        all_pairs.append((a,b,t,packets))
def output(a,b,t,H,C): return pinned_check(a,b,t,Digest(),C)
G["main"].__globals__["check"]=output
t0=time.perf_counter()
G["main"]()
assert len(all_pairs)==28335
oldhash=old.hexdigest()
assert oldhash=="ec0e4ce8cb1faafae0b8b8ca8df1cf4b833c6ff659f453c48bafca29cf992013"
right={}
for a,b,t,packets in all_pairs:
    c=a+b-2+t
    rr=rank(a,b,c)
    k=(a,b,rr)
    prev=right.get(k)
    if prev is None or prev[0]<t:
        right[k]=(t,packets)
saved=len(all_pairs)-len(right)
print("right_endpoints_without_other_branches",len(right),"skipped",saved,flush=True)

def stats(rows):
    packet_shape=set()
    profile=set()
    cap=set()
    delivery=set()
    by_a=Counter()
    for a,b,t,packets in rows:
        M,K,d,e,X=pinned_graph(a,b,t)
        P=[]
        for k,(q,mask) in enumerate(packets):
            key=(M[k],d[k],q,mask)
            packet_shape.add(key)
            n=M[k]-q
            sec=[]
            for l,h in [(0,n),(n,M[k])]:
                prefix=0
                for j in range(l,h):
                    bit=(mask>>j)&1
                    sec.append(prefix+(max(d[k]+l-j,0))*bit)
                    prefix+=bit
            assert all(0<=s<=d[k] for s in sec)
            counter=Counter(sec)
            p=tuple(sorted((d[k]+1-x,nr) for x,nr in counter.items()))
            s=tuple(sorted((1+x,nr) for x,nr in counter.items()))
            profile.update((p,s))
            P.append((p,s,sum(sec)))
        for g in range(a):
            i,j=(g-2)%a,(g-3)%a
            ps,ss=P[i][0],P[j][1]
            cap.add((e[g],K[g],ps,ss))
            supply=M[i]*d[i]-P[i][2]+P[j][2]
            assert supply>=X[g]
            delivery.add((X[g],supply))
            by_a[a]+=1
    return dict(len_packets=len(packet_shape),unique_histograms=len(profile),
                unique_capacity_pairs=len(cap), unique_delivery_inequalities=len(delivery),
                receiver_instances=sum(by_a.values()),receiver_instances_by_a=dict(by_a))

all_stats=stats(all_pairs)
right_stats=stats((a,b,t,pk) for (a,b,r),(t,pk) in right.items())
print("all",json.dumps(all_stats,sort_keys=True))
print("right",json.dumps(right_stats,sort_keys=True))
print("wall_s",round(time.perf_counter()-t0,3),"maxrss_kib",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
