from fractions import Fraction as F
from math import gcd,lcm,prod
from random import Random
rng=Random(1052)
# Exact threshold comparisons (no floating point).
assert 2**9<5**4
assert 2**16<5**7
assert 2**2<5 and 2**1<5
print("exact threshold tests: 2^9<5^4, 2^16<5^7")
# Construct synthetic affine blocks with forced denominator poles, not prime paths.
# The known length-two word ensures Gprod divisible by 939.
def block(ms,k,q):
    M=prod(ms);V=sum(prod(ms[j+1:]) for j in range(len(ms)))
    J=gcd(V,M-1);G=(M-1)//J;U=V//J;C=G*q-U
    p=q
    for m in ms*k:p=m*p-1
    assert p*G==C*M**k+U and p>=1+(q-1)*M**k
    return M,J,G,U,C,p,k,q
count=0;factor_checks=0;resource_checks=0
for _ in range(100):
    blocks=[block([2**39*5**58,2**39*5**2],rng.choice([2,3,4,6]),rng.randrange(7,50))]
    for j in range(rng.randrange(4)):
        blocks.append(block([rng.choice([2,8,20,50]) for i in range(rng.randrange(1,5))],rng.choice([2,3,4,6]),rng.randrange(7,50)))
    X=max(b[5].bit_length() for b in blocks)+rng.randrange(0,50)
    B=2**X;Y=(5**X).bit_length()-1
    J=prod(b[1] for b in blocks);Gprod=prod(b[2] for b in blocks)
    assert Gprod%939==0
    A=Gprod//939 # synthetic root-product bound, not a claim of exact H2 zero
    L=lcm(*(b[6] for b in blocks));s=sum(L//b[6] for b in blocks)
    QL=prod((b[7]-1)**(L//b[6]) for b in blocks)
    assert (939*A*J)**L * QL < B**s
    colors=[rng.randrange(2) for b in blocks]
    rs=[colors.count(i) for i in (0,1)]
    As=[A,1] if rng.randrange(2) else [1,A]
    roots=[As[i]*prod(b[5] for b,col in zip(blocks,colors) if col==i) for i in (0,1)]
    rho=[F(3*5**X,4*2**Y),F(313*2**Y,160*5**X)]
    if any(rho[i]*roots[i]<=1 for i in (0,1)):continue
    # choose synthetic inside smooth products obeying actual inequality D_in<rho_i R_in.
    # Always retain enough total binary w and five h for nonnegative outside budgets.
    W2=min(X,(rho[0]*roots[0]).numerator.bit_length()//3)
    while 5**W2>=rho[0]*roots[0] and W2:W2-=1
    H5=min(Y-6,(rho[1]*roots[1]).numerator.bit_length()-1)
    while 2**H5>=rho[1]*roots[1] and H5:H5-=1
    assert 5**W2<rho[0]*roots[0] and 2**H5<rho[1]*roots[1]
    Wo=X-W2;Ho=Y-6-H5
    # exact raised comparisons (all constants and strict directions).
    assert (5**Wo * B**rs[0])**L * B**s > (1252*2**Y*J)**L * QL
    assert (2*2**Ho * B**rs[1])**L * B**s > (15*5**X*J)**L * QL
    assert (5**Wo*2**Ho*B**len(blocks))**L * B**s > (10*2**Y*5**X*J)**L * QL
    P=[prod(b[5] for b,col in zip(blocks,colors) if col==i) for i in (0,1)]
    LpL=prod((b[5]-1)**(L//b[6]) for b in blocks)
    assert (939*A*J)**L*QL < LpL
    assert (5**Wo*P[0])**L*LpL > (1252*2**Y*J)**L*QL
    assert (2*2**Ho*P[1])**L*LpL > (15*5**X*J)**L*QL
    assert (5**Wo*2**Ho*P[0]*P[1])**L*LpL > (10*2**Y*5**X*J)**L*QL
    resource_checks+=6
    # Generic exterior factorization identity, not actual UPN.
    T=[F(b[3],b[4]*b[0]**b[6]) for b in blocks]
    assert all(Ti<=F(1,(b[7]-1)*b[0]**b[6]) for Ti,b in zip(T,blocks))
    prodT=prod(1+v for v in T)
    assert F(1)-1/prodT<=sum(T)
    factor_checks+=len(blocks)
    count+=1
assert count>0
print("synthetic cutoff/divisibility controls:",count)
print("individual and joint resource comparisons:",resource_checks)
print("exterior per-block bounds:",factor_checks)
print("PASS: conditional exact arithmetic tests; no claim of actual UPN or full H2 proof")
