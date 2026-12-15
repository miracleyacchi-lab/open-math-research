"""Exact finite controls for the two universal proofs. Synthetic forests are not UPNs."""
from fractions import Fraction as F
from math import prod, ceil
from random import Random
from itertools import product

rng=Random(1052)
def trans(n):
    assert n>=0
    bits='0'+bin(n)[2:]+'0'
    return sum(a!=b for a,b in zip(bits,bits[1:]))
def wt(n):return n.bit_count()
def floorlog2(n):return n.bit_length()-1
def runs(S):
    ans=[]
    for s in S:
        if ans and ans[-1][1]+1==s: ans[-1]=(ans[-1][0],s)
        else: ans.append((s,s))
    return ans
def corrections(H,S):
    direct=[(1,H-s,0) for s in S]
    compact=[]
    for b,c in runs(S):compact += [(1,H-b+1,0),(-1,H-c,0)]
    return min((direct,compact),key=len)
def multiply(A,B):
    return [(s*t,i+j,k+l) for s,i,k in A for t,j,l in B]
def evaluate(A):return sum(s*(1<<i)*5**k for s,i,k in A)

# Each synthetic core node has (core h,w,children,pure unary heights above).
def node(depth):
    if depth==0:children=[]
    else:children=[node(depth-1) for _ in range(rng.randrange(3))]
    w=rng.randrange(3)
    if len(children)==1 and w==0:w=1
    return rng.randint(1,7),w,children,[rng.randint(1,7) for _ in range(rng.randrange(8))]
def expand(v):
    h,w,children,hs=v
    S=[0]
    for hh in hs:S.append(S[-1]+hh)
    H=S[-1]
    A=[(1,H+h,w)]
    p=(1<<h)*5**w
    HH=H+h;WW=w;K=1;T=sum(j>1 for j in hs)
    c=corrections(H,S); bounds=[1+len(c)]
    for u in children:
        q,B,HH0,WW0,K0,T0,b=expand(u)
        p*=q;A=multiply(A,B)
        HH+=HH0;WW+=WW0;K+=K0;T+=T0;bounds+=b
    p-=1
    for hh in hs:p=(p<<hh)-1
    A += [(-s,j,k) for s,j,k in c]
    assert evaluate(A)==p
    assert all(0<=j<=HH and 0<=k<=WW for _,j,k in A)
    assert (1,HH,WW) in A
    assert len(A)<=prod(bounds)
    assert F(prod(bounds))<=F(3*K+2*T,K)**K
    return p,A,HH,WW,K,T,bounds

for _ in range(500):
    P=1;A=[(1,0,0)];K=T=HH=WW=0;bounds=[]
    for j in range(rng.randint(1,2)):
        p,B,h,w,k,t,b=expand(node(rng.randrange(3) if j==0 else rng.randrange(2)))
        P*=p;A=multiply(A,B);HH+=h;WW+=w;K+=k;T+=t;bounds+=b
    assert evaluate(A)==P and len(A)<=prod(bounds)
    assert all(i<=HH and k<=WW for _,i,k in A)
    assert trans(P)<=2*len(A)*(1+floorlog2(5**WW))
print("500 synthetic forest expansion and transition controls passed")

for _ in range(3000):
    x=rng.getrandbits(rng.randrange(1,150));k=rng.randrange(150)
    assert abs(trans(x+(1<<k))-trans(x))<=2
    if x>=(1<<k):assert abs(trans(x-(1<<k))-trans(x))<=2
for a in range(3,202,2):
    assert trans(((1<<a)+1)//3)==a-1
for q in (3,5,7,11,13,17,19,23,29,31):
    for j in range(1,4):
        b=q**(j-1)
        Q,R=divmod((1<<(q*b))+1,(1<<b)+1)
        assert R==0 and trans(Q)>=q-1
print("signed transitions and 130 exact quotient controls passed")

# Infinite eventually periodic digit streams, for independent exact tests of (7).
# Binary places are indexed from 1; prefix followed by infinite repeats of block.
def theta(pref,block):
    A=int(pref,2) if pref else 0
    B=int(block,2)
    return F(A,1<<len(pref))+F(B,(1<<len(pref))*((1<<len(block))-1))
def finite_positions(pref,block,U):
    bits=pref+block*((max(0,U-len(pref))+len(block)-1)//len(block))
    return [i+1 for i,b in enumerate(bits[:U]) if b=='1']
def test_family(data,UU):
    m=len(data)
    Z=prod(F(p)-theta(pre,blk) for p,pre,blk in data)
    D=Z.denominator
    nu=(D&-D).bit_length()-1
    odd=D>>nu
    if odd==1:return 0
    J=floorlog2(odd)
    C=sum(prod(d[0] for j,d in enumerate(data) if j!=i) for i in range(m))
    kappa=(D*C).bit_length() # ceil(log2(DC+1))
    count=0
    for U in UU:
        bs=[];terms=[(1,0,0)];Z_U=F(1)
        for p,pre,blk in data:
            S=finite_positions(pre,blk,U)
            rr=len(runs(S))
            b=wt(p)+min(len(S),2*rr)
            bs.append(b)
            Z_U*=F(p)-sum((F(1,1<<s) for s in S),F(0))
            # Individual factor expansion verifies equality and count.
            G=[(1,U+k,0) for k in range(p.bit_length()) if (p>>k)&1]
            G += [(-s,k,l) for s,k,l in corrections(U,S)]
            val=evaluate(G)
            assert val==((p<<U)-sum(1<<(U-s) for s in S))
            assert len(G)==b
            # Avoid huge product expansion for large m; count is exact without expanding.
        I=Z_U*(1<<(m*U))
        assert I.denominator==1
        assert 0<=Z_U-Z<=F(C,1<<U)
        assert trans(I.numerator)<=2*prod(bs)
        if U>=kappa:
            n=U-kappa
            assert (Z_U*(1<<n))//1==(Z*(1<<n))//1
            if n>nu:
                digits=((Z*(1<<n))//1)% (1<<(n-nu))
                bits=f"{digits:0{n-nu}b}"
                assert all(len(s)<=J for s in bits.split('0'))
                assert all(len(s)<=J for s in bits.split('1'))
        assert U<=kappa+nu+J*(2*prod(bs)+1)
        count+=1
    return count

count=0
for _ in range(300):
    m=rng.randint(1,5);data=[]
    for i in range(m):
        l=rng.randrange(8);k=rng.randrange(2,11)
        pref=''.join(rng.choice('01') for _ in range(l))
        # Nonconstant block to allow rational non-dyadic tails.
        v=rng.randrange(1,(1<<k)-1)
        block=f'{v:0{k}b}'
        data.append((rng.randrange(2,100),pref,block))
    count+=test_family(data,(0,1,5,10,20,40,100,180,300))
assert count>2000
print("periodic rational-product cutoff controls:",count)
# The abstract theorem cannot exclude all finite-ray products: for two infinite
# streams with h=3 and h=7 (odd, type III-compatible), theta=1/7 and 1/127.
# Their product is rational non-dyadic.
# These streams are digit models, not infinite prime chains.
sample=[(13,'','001'),(43,'','0000001')]
z=prod(F(p)-theta(a,b) for p,a,b in sample)
assert z.denominator%2==1 and z.denominator>1
assert test_family(sample,(1,10,100,1000))==4
print("dense rational two-stream illustrative model:",z)
# Type-I congruences and genuine 5-adic denominator also do not suffice in a
# source-blind rational digit model. Heights 1,1,1,17 recur; both starts 1 mod15.
pat='111'+'0'*16+'1'
model=[(31,'',pat),(61,'',pat)]
zm=prod(F(p)-theta(a,b) for p,a,b in model)
assert zm.denominator%25==0 and zm.numerator%5!=0
assert test_family(model,(1,10,100,1000))==4
print("type-I 5-adic rational model (not prime rays):",zm)
print("all checks passed")
