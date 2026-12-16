from math import gcd,prod
from sympy import factorint, isprime

def v_b(n,b):
    h=0
    while n%b==0:
        n//=b;h+=1
    return h

# Direct inverse-residue obstruction for arbitrary odd b with b^g=1 (mod 4).
residue=0
for b in range(3,22,2):
    for g in range(1,8):
        L=b**g+1
        if L%4!=2: continue
        for h in range(0,8*g+1):
            inv=pow(pow(b,h,L),-1,L)
            assert inv%4==pow(b,h,4)
            # Every positive d with d*b^h=3 (mod 4), d*b^h=1 (mod L)
            # is inv plus a positive odd multiple of L.
            first=inv+L
            assert first>=L+1 and first*pow(b,h,4)%4==3
            assert first*pow(b,h,L)%L==1
            residue+=1
print('inverse residue controls:',residue)

# Independent checks of the theorem for actual prime divisors of b^E+1;
# no assumption that the integer comes from a unitary perfect number.
# Complete factorization of these finite test values is verified by product.
controls=0; nonprimitive=0; oddpart_composite=0
for b in (3,5,7,9,11,13,15,17,19,21):
    for E in range(3,19):
        Q=b**E+1
        if Q%4!=2: continue
        gs=[g for g in range(1,E) if E%g==0 and (E//g)%2==1]
        if not gs: continue
        fac=factorint(Q)
        assert prod(p**k for p,k in fac.items())==Q and all(isprime(p) for p in fac)
        for p in fac:
            if p==2: continue
            p=int(p); h=v_b(p+1,b); M=Q//p
            assert h<E and (M+1)%b**h==0
            d=(M+1)//b**h
            assert d*pow(b,h,4)%4==3
            for g in gs:
                L=b**g+1
                assert d>=L+1
                if L%p==0:
                    assert d>b**(E-2*g+1)
                    nonprimitive+=1
                controls+=1
            G=E&-E; u=E//G
            if u>1 and not isprime(u):
                # Exact version of E <= log_b(d-2)^2/G.
                from math import isqrt
                k=isqrt(G*E)
                if k*k<G*E:k+=1
                assert d-2>=b**k
                oddpart_composite+=1
print('prime-divisor controls:',controls,'lower-factor cases:',nonprimitive,'composite odd-part controls:',oddpart_composite)

# Actual fifth UPN: five forest 79 ->157 ->313, g=4 has no proper
# full-source quotient, but check all downward-closed prefix identities.
e=4; X=3; Y=6; P=[79,157,313]; H=W=0; roots=set()
for p in P:
    r=p+1; h=v_b(r,2); r//=2**h; w=v_b(r,5); r//=5**w
    ch={q for q in roots if r%q==0}
    assert prod(ch)==r
    roots=(roots-ch)|{p}; H+=h; W+=w
    z=2**(Y+1-H)*prod(roots)-5**(X+W)
    assert z>0 and (z%4==3 if H<Y else z==1)
print('known fifth UPN prefix controls: PASS')
