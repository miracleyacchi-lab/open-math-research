"""Independent direct cyclotomic recursion and baby-step giant-step checks."""
from fractions import Fraction as F
from math import isqrt,prod
from itertools import product
from pathlib import Path
import json

def isprime(n):
    if n<2:return False
    d=2
    while d*d<=n:
        if n%d==0:return False
        d+=1
    return True

def bsgs_table(K):
    mod=1<<K;order=1<<(K-2);n=isqrt(order-1)+1
    table={};v=1
    for j in range(n):
        table[v]=j;v=v*5%mod
    stride=pow(v,-1,mod)
    def log(x):
        for i in range(n+1):
            if x in table:
                t=i*n+table[x]
                if t<order:return t
            x=x*stride%mod
        raise AssertionError('no discrete logarithm')
    return log

def main():
    data=json.loads(Path(__file__).with_name('verification.json').read_text())
    ncheck=0
    for row in data['beta_residues']:
        K=row['K'];mod=1<<K;H=[h for h in range(3,K) if h%2 and isprime(h) and isprime(2**h-1)];assert H==row['eligible_exponents']
        log=bsgs_table(K)
        got=[]
        for bits in product((0,1),repeat=len(H)):
            hs=[h for h,b in zip(H,bits) if b];v=prod(1-2**h for h in hs)
            z=-pow(3*v,-1,mod)%mod;t=log(z);assert pow(5,t,mod)==z
            got.append({'t':t,'exponents':hs});ncheck+=1
        got.sort(key=lambda r:r['t']);assert got==row['rows']
    nc=0
    for b in (8,16,32):
        ps={}
        for d in range(1,82,2):
            Q=2**(b*d)+1
            for i,v in ps.items():
                if d%i==0:
                    assert Q%v==0;Q//=v
            ps[d]=Q
            # The normalized packet and its integer dyadic power are computed directly.
            H=Q.bit_length();FQ=F(2**H,Q)
            if Q<2**(H-1):raise AssertionError
            if Q<2**(H-1)+2:pass
            # Reconstruct radical and phi by trial division / inclusion-exclusion.
            qs=[q for q in range(3,d+1,2) if d%q==0 and isprime(q)]
            rad=prod(qs);M=b*(d//rad);degree=b*prod((q-1) for q in qs)*(d//rad)
            R=F(Q,2**degree);y=F(1,2**M);S=y**3/(1-y*y)
            if len(qs)%2:
                assert H==degree
                assert FQ>= (1+y)*(1-S)>1/((1-5*y/8)*(1-y/3))
                assert FQ<1+2*y
            else:
                assert H==degree+1 and FQ>F(3,2)
            nc+=1
    # Independent finite full exponent check of the congruence rules and small-modulus obstruction.
    modchecks=0
    for k in range(3,25):
        for q in range(3,100,2):
            if not isprime(q):continue
            for j in range(1,17):
                r=j-1;forced=(j%2==0) if ((k%2==1 and q==3) or (k%2==0 and q==5)) else (j%2==1)
                if not forced:continue
                M=2**k*q**r
                assert M%3==2 or M%5 in (1,4)
                if M%3==2:assert (M+1)%3==0 and M+1>3
                if M%5==4:assert (M+1)%5==0 and M+1>5
                if M%5==1:assert pow(2,(M+2)%10,11)==3
                modchecks+=1
    print(json.dumps({'status':'INDEPENDENT_EXACT_MATCH','residues_checked':ncheck,'cyclotomic_checks':nc,'modular_checks':modchecks,'scope':'finite arithmetic checks; universal proof in README.md'},indent=2,sort_keys=True))
if __name__=='__main__':main()
