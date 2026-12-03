"""Independent exact checker: direct modular orbits, CRT roots, Young bounds.
Use separate b runs to keep computation bounded. No external package required.
"""
import json,sys
from math import gcd,isqrt
from fractions import Fraction as F
K=int(sys.argv[1]) if len(sys.argv)>1 else 10**8
bs=[int(sys.argv[2])] if len(sys.argv)>2 else [2,4]
ref=json.load(open('audit.json'));P=ref['period'];filters=ref['filters']
# Validate primality and exact residues by independent orbit computation.
def prime(p):
    if p<2:return False
    if p%2==0:return p==2
    return all(p%q for q in range(3,isqrt(p)+1,2))
A=bytearray(P+1);A[2::2]=b'\1'*(P//2)
for p,o,z in filters:
    assert prime(p)
    residues=[];v=1
    for i in range(1,o+1):
        v=v*5%p
        if i<o:assert v!=1
        if 2*v%p==1:residues.append(i%o)
    assert v==1 and residues==[z] and P%o==0
    for n in range(z or o,P+1,o):A[n]=0
C=[0];S=[0]
for n in range(1,P+1):
    C.append(C[-1]+A[n]);S.append(S[-1]+n*A[n])
assert C[-1]==ref['period_count'] and S[-1]==ref['period_sum']
assert max(24*c-5*n for n,c in enumerate(C))==ref['max_count_24']<=48
assert max(5*c-n for n,c in enumerate(C))==ref['max_count_5']<=40
assert max(48*s-5*n*n-96*n for n,s in enumerate(S))==0
assert max(10*s-n*n-70*n for n,s in enumerate(S))==0
assert 24*C[-1]<=5*P and 5*C[-1]<=P and 2*S[-1]-P*C[-1]<=-2*P
# Independent all-integer cap calculation by scanning Young's analytic upper bound.
r=0;product=1;p=3
while True:
    if prime(p) and p!=5:
        if p*product>K:break
        product*=p;r+=1
    p+=2
l=next(i for i in range(1+K.bit_length()) if 5**i>=K)
A0=(r*(r+2*l)+1)//2
U=next(i for i in range(A0+1) if i*i>=A0)
# Match primary results using K=100m; the output records the independent whole rows.
ref_rows=[x for x in map(json.loads,open(f'closure_{K//10**6}m.jsonl')) if 'e' in x]
rows=[]
for b in bs:
    H0,W0=(4,0) if b==2 else (6,1)
    B2=2*W0+H0+4+r+K.bit_length()
    upper=F(441*(2*U+3)**2,1600)+F(21*B2,20)
    E=max(n for n in range(int(upper)+1) if 40*n<=21*B2 or (40*n-21*B2)**2<441*(2*U+3)**2*n)
    # Check the absence of leaves by testing ALL even w in the derived interval,
    # exact trial division of the labels, and integer source divisibility.
    es=[n for n in range(41,E+1) if n%(2*b)==b and gcd(n//b,105)==1]
    leafps=[2*5**w-1 for w in range(2,isqrt((7*E-1)//16)+1,2) if prime(2*5**w-1)]
    assert all((5**e+1)%p for e in es for p in leafps)
    b2=2*W0+H0+2+r+K.bit_length()
    # e < sqrt(e*A0)+b2/2 implies e < A0+2*(b2/2) by Young.
    E0=max(n for n in range(A0+b2+1) if 2*n<=b2 or (2*n-b2)**2<4*A0*n)
    E=min(E,E0);es=[e for e in es if e<=E]
    assert [e for e in es]==[x['e'] for x in ref_rows if x['b']==b]
    for e in es:
        assert prime(e//b)
        Q,rem=divmod(5**e+1,5**b+1);assert not rem
        nnode=ndiv=ntest=0;hits=[];stack=[(Q,K,-1,0,())]
        while stack:
            R,B,prev_w,prev_p,roots=stack.pop();nnode+=1
            if R==1:hits.append(roots);continue
            assert R>1
            def valuation(n):
                t=0
                while n%5==0:n//=5;t+=1
                return t
            wmax=max(valuation(R-1),valuation(R+1))
            for w in range(max(0,prev_w),wmax+1):
                f=5**w
                # p = 1 + 2e*k; p+1 = 2(1+e*k); 1+e*k = 0 mod 5^w.
                k0=(-pow(e,-1,f))%f if f>1 else 0
                if k0==0:k0=f
                kmax=(f*B-1)//e
                for k in range(k0,kmax+1,f):
                    ntest+=1
                    p=1+2*e*k
                    if (w,p)<=(prev_w,prev_p):continue
                    J=(1+e*k)//f
                    if J<=1 or J%2==0 or J%5==0:continue
                    if R%p:continue
                    # No root primality assumption: relax to every odd divisor
                    # satisfying the same h, w, and order divisibility conditions.
                    ndiv+=1
                    stack.append((R//p,B//J,w,p,roots+((w,J,p),)))
        assert not hits
        # For this dataset the stronger primary individual w cap discards no retained
        # transitions, although the independent search does not use it.
        refrow=next(x for x in ref_rows if x['e']==e)
        assert nnode==refrow['counts']['nodes'] and ndiv==refrow['counts']['divisor_hits'],(e,nnode,ndiv,refrow)
        row=dict(b=b,e=e,cap=E,leaf_prime_labels=leafps,nodes=nnode,divisor_hits=ndiv,CRT_candidates=ntest,hits=[])
        rows.append(row);print(json.dumps(row),flush=True)
print(json.dumps(dict(K=K,b=bs,rows=len(rows),nodes=sum(x['nodes'] for x in rows),CRT_candidates=sum(x['CRT_candidates'] for x in rows),divisor_hits=sum(x['divisor_hits'] for x in rows),all_closed=True,prefix_checks=P+1)),flush=True)
