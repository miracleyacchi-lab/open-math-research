from fractions import Fraction
from math import prod
from itertools import product
import json

def digits(x,b):
    out=[]
    while x:
        x,r=divmod(x,b);out.append(r)
    return out

def runs(x):
    d=[0]+digits(x,2)+[0]
    return sum(u!=v for u,v in zip(d,d[1:]))

def inner(x,b):return sum(0<d<b-1 for d in digits(x,b))

counts={"signed_sums":0,"source_prefixes":0,"base5_digits":0}
for sign in product((-1,0,1),repeat=9):
    n=sum(s*2**i for i,s in enumerate(sign))
    if n>=0:
        assert runs(n)<=2*sum(s!=0 for s in sign)
        counts["signed_sums"]+=1
for a in range(2,401):
    for V in (3,5,7,11,13,25,31,125):
        if (2**a+1)%V:continue
        R=(2**a+1)//V
        n=a-1;T=Fraction(1,V);Q=Fraction(R,2**a)
        assert 0<Q-T<Fraction(1,V*2**n)
        assert int(Q*2**n)==int(T*2**n)
        bits=digits(int(T*2**n),2)+[0]*n
        bits=bits[:n]
        streak=0;last=None
        for b in bits:
            streak=streak+1 if b==last else 1
            assert streak<=(V-1).bit_length()
            last=b
        assert n<=(V-1).bit_length()*(runs(R)+1)
        counts["source_prefixes"]+=1
for e in range(1,501):
    R=(5**e+1)//2
    assert digits(R,5)==[3]+[2]*(e-1)
    assert inner(R,5)==e
    counts["base5_digits"]+=1
print(json.dumps(counts,sort_keys=True))
