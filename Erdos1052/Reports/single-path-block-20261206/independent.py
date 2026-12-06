"""Independent small integer replay: trial division, greedy forward expansion and direct modular table."""
import json, math
from collections import Counter
C=Counter()
def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,math.isqrt(n)+1,2))
def ds(n):
    out=set()
    for j in range(1,math.isqrt(n)+1):
        if n%j==0:out.update([j,n//j])
    return sorted(out)
def greedy(B,S):
    # subtract largest available power, recover gaps in forward order
    hs=[];last=S
    while B:
        j=B.bit_length()-1
        hs.append(last-j);last=j;B-=1<<j
    assert last==0 and all(h>=1 for h in hs)
    return hs
for a in range(1,22):
    for c in ds((1<<a)+1):
        for s in range(1,26-a):
            if ((1<<s)-1)%c:continue
            b=((1<<s)-1)//c
            hs=greedy(b,s);p=((1<<a)+1)//c;ps=[]
            for h in hs:p=(p<<h)-1;ps.append(p)
            assert c*p==(1<<(a+s))+1
            C['endpoint_checks']+=1
            if c>1:
                z=2%c;d=1
                while z!=1:z=z*2%c;d+=1
                assert d%2==0;d//=2
                assert a%d==0 and s%(2*d)==0 and (a//d)%2==1
                b0=((1<<(2*d))-1)//c
                w=greedy(b0,2*d)
                assert hs==w*(s//(2*d))
                C['period_checks']+=1
                for k in range(1,s//(2*d)+1):
                    assert c*ps[k*len(w)-1]==(1<<(a+2*d*k))+1
                    C['period_endpoint_checks']+=1
            if not all(prime(p) for p in ps):continue
            C['arithmetic_prime_path_controls']+=1
            if c>1:
                assert c==(1<<d)+1
                assert hs==([d+1]+[1]*(d-1))*(s//(2*d))
                for k in range(1,s//(2*d)+1):assert prime(a//d+2*k)
for v in range(1,11):
    r=v
    for i in range(1,11):
        r=(2*r)%11
        if r==10:break
    else:raise AssertionError(v)
    C['eleven_table_checks']+=1
print(json.dumps(dict(counts=dict(sorted(C.items())),scope='independent small arithmetic replay, no H2 solutions'),sort_keys=True,indent=2))
