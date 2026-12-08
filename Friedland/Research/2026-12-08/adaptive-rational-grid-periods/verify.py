"""Exact local grid witness replay, GF(2). Python integer bit operations only."""
from random import Random
from math import gcd

def rank2(a,p,q,s,R,C,seed):
    rng=Random(seed); piv={}
    def v(d): return rng.randrange(1,1<<d)
    def bits(x):
        while x:
            z=x&-x; yield z.bit_length()-1; x^=z
    def pair(x,y,d): return sum(y<<(i*d) for i in bits(x))
    def put(x):
        while x:
            k=x.bit_length()-1
            if k not in piv: piv[k]=x; return
            x^=piv[k]
    def row(x,y):
        xy=pair(x,y,p)
        for k in range(q): put(pair(xy,1<<k,q))
    def col(x,z):
        xz=pair(x,z,p*q)
        for j in range(p): put(xz<<(j*q))
    for _ in range(s):
        x,y,z=v(a),v(p),v(q); yz=pair(y,z,q)
        for i in range(a): put(yz<<(i*p*q))
        row(x,y); col(x,z)
    for _ in range(R): row(v(a),v(p))
    for _ in range(C): col(v(a),v(q))
    return len(piv)

def independent(a,p,q,s,R,C,seed):
    # Build literal binary matrix by coordinate-index products; eliminate
    # in the opposite direction. Same integer factors and same seed.
    rng=Random(seed); piv={}
    def v(d):
        x=rng.randrange(1,1<<d);return [(x>>i)&1 for i in range(d)]
    def basis(d):return [[int(i==j) for i in range(d)] for j in range(d)]
    def put(x,y,z):
        t=0
        for i in range(a):
            for j in range(p):
                for k in range(q):
                    if x[i] and y[j] and z[k]:t|=1<<((i*p+j)*q+k)
        while t:
            low=t&-t
            if low not in piv:piv[low]=t;return
            t^=piv[low]
    A,B,D=basis(a),basis(p),basis(q)
    for _ in range(s):
        x,y,z=v(a),v(p),v(q)
        for e in A:put(e,y,z)
        for e in D:put(x,y,e)
        for e in B:put(x,e,z)
    for _ in range(R):
        x,y=v(a),v(p)
        for e in D:put(x,y,e)
    for _ in range(C):
        x,z=v(a),v(q)
        for e in B:put(x,e,z)
    return len(piv)

def uniform_cases(u,n,d,e):
    h=n-u; t=h//gcd(h,d); v=h//gcd(h,e)
    assert (u*d*e)%n==0
    s=u*d*e//n
    for B in range(1,t+1):
        for C in range(1,v+1):
            if u*(d*B+e*C-2)%h:continue
            if d==e and B>C:continue
            a=u*(d*B+e*C-2)//h
            assert a>0
            yield B,C,a,d,e,s,s*(C-1),s*(B-1)

def run(u,n,d,e):
    print('SLOPE',u,n,'WIDTHS',d,e,flush=True)
    for B,C,a,p,q,s,R,K in uniform_cases(u,n,d,e):
        target=a*p*q
        for seed in range(128):
            rr=rank2(a,p,q,s,R,K,seed)
            if rr==target:break
        else:
            print('FAIL',B,C,a,p,q,s,R,K,rr,target,flush=True);continue
        ri=independent(a,p,q,s,R,K,seed)
        assert ri==target
        print('PASS',B,C,a,p,q,s,R,K,'seed',seed,'rank',rr,'independent',ri,flush=True)

if __name__=='__main__':
    run(7,25,5,5)
