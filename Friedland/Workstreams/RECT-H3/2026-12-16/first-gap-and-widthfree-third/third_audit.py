"""Independent interval enumeration and arithmetic audit of the third-width manifest.
Arguments are a freshly generated third.tsv and a full third.log.
Run without -O. This does not replace the separate rank replay by quick.cpp."""
from collections import Counter
from fractions import Fraction as Fr
from math import gcd
import sys

def coverage():
    for a in range(9,65):
        for b in range(a,65):
            L=a+b-2
            groups={}
            # For c >= aL/2 the defect abL/(L+c) is strictly below 2b.
            for c in range(L+1,min((a-1)*(b-1),(a*L+1)//2)):
                E=a*b*L//(L+c)
                if 2*b<E<=3*b:
                    groups.setdefault(E,[]).append(c)
            for E,v in groups.items():
                assert len(v)==v[-1]+1-v[0]
                yield (a,b,E),v

def check_record(a,b,E,k,kind,m):
    assert 3<=k<=a and b>2*k-2
    if kind=="marked":
        assert k<a and k<=m<b
        s=a-k
        t=a+m-2
        n=b-m
        q,extra=divmod(E-t,n)
        h=q+bool(extra)
        assert q>=1 and 2<=h<=k+1
        assert a-q<=s+(a-1)//(h-1)
        assert a*m-t-k<=k*s//(h-1)+(m-k)*(s+(a-1)//(h-1))
        return
    assert 0<=m<=a+k-2
    B=b-k
    y=E-m
    h=1+(y-1)//B
    assert h>=2
    if kind=="higher":p=max(k,h+(h-1)*max(k-h,0),m-k+1)
    else:
        assert (kind,k,h) in (("fivecore",5,3),("poles",6,3))
        p=max(k+1,m-k+1)
    assert k<=p<a and m<=p+k-1 and m<=(p-1)*k
    assert B>=k*h and (a-p)*(B//h)>=(a-1)*k-m

def check_scalar(a,b,E,c,k):
    L=a+b-2
    Q=Fr(E,L)
    u=Q-1
    U=Fr(L,c-L)
    C1=Q**2/u
    C=max(C1,Q+(1+U)/u,1+u*(1+U)+1/u)
    assert k>=C or (u>=1 and E<=(k+1)*(b-1) and k>=Q+1+max(U,1/u))
    v=k*(Fr(b-2*k+2,b-k+1) if E>2*(L-1) else 1)
    assert v>=C or (u>=1 and u/U-1>=Fr(a+k-3,L)*(u*u-1) and v>=C1)

def check_integer(a,b,E,c,k):
    L=a+b-2
    r=a*b-E
    K=1+(E-1)//(b-1)
    for w in range(1,L):
        for g in range(1,E-L+1):
            z=g+w
            if (c-w)*g<=(r-E-(c-L))*w:continue
            if L-w<=b-K+1 and (c-L)*z<=(r-E-(L-w))*w:continue
            shared=0 if L-w<=b-k else min(g,max(0,E-2*L+2))
            assert k*((L-w)*g-(k-1)*shared)+max(0,1+r*w-c*z)>z*(E-z)

def main(table,log):
    seen={}
    for line in open(table,encoding="ascii"):
        row=line.split()
        a,b,E,lo,hi,x=map(int,row[:6])
        m,k,t=row[6],int(row[7]),int(row[8])
        assert len(row)==9 and (a,b,E) not in seen
        seen[(a,b,E)]=lo,hi,x,m,k,t
    witness={}
    seeds=Counter()
    peak=columns=0
    for line in open(log,encoding="ascii"):
        a,b,c,E,seed,pad,size,rank=map(int,line.split())
        assert (a,b,E) not in witness
        witness[(a,b,E)]=c
        L=a+b-2
        f=E-L
        assert E==a*b*L//(L+c) and c*f==rank and 1<=seed<=12 and size<=3000
        assert pad==min(6*f,(max(6,(f-L+9)//2) if f>=L-3 else 0)+(seed-1)*(f//4+1))
        seeds[seed]+=1
        peak=max(peak,size)
        columns+=rank
    counts=Counter()
    by_method=Counter()
    through_rank=den_tail=0
    max_a=max_b=0
    for key,cs in coverage():
        a,b,E=key
        L=a+b-2
        r=a*b-E
        lo,hi,x,m,k,t=seen.pop(key)
        assert (lo,hi)==(min(cs),max(cs))
        counts[m]+=1
        by_method[m]+=len(cs)
        if m=="normal":
            f=E-L
            assert f<=9 or f*f-2*f<=L
        elif m=="positive":
            assert any(i*(L-i+1)<=E<=i*L for i in range(1,a+1))
        elif m=="divisible":
            assert r%a==0 or (a%2==0 and r%(a//2)==0)
        else:
            assert x==max((c for c in cs if c//gcd(r,c)>4),default=0)
            den_tail+=sum(c>x for c in cs)
            if m=="reduced":assert x==0
            elif m=="rank":
                assert x==witness.pop(key)
                through_rank+=sum(c<=x for c in cs)
                max_a=max(max_a,a)
                max_b=max(max_b,b)
            else:
                kind,how=m.split("_")
                check_record(a,b,E,k,kind,t)
                assert how in {"scalar","integer"} and x in cs
                (check_scalar if how=="scalar" else check_integer)(a,b,E,lo if how=="scalar" else x,k)
    assert not seen and not witness
    print("PASS manifest",sum(counts.values()),"triples",sum(by_method.values()),"reduced tails",den_tail)
    print("intervals by method",sorted(counts.items()))
    print("triples by interval label (including reduced tails)",sorted(by_method.items()))
    print("rank cases",sum(seeds.values()),"triples through rank",through_rank,"seeds",sorted(seeds.items()))
    print("largest successful window",peak,"sum columns",columns,"max_a",max_a,"max_b",max_b)

if __name__=="__main__":
    main(*sys.argv[1:])

